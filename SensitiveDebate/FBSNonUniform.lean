import SensitiveDebate.FBSDebate
import SensitiveDebate.FBSLowerBound

/-!
# Exact Instance-Optimal FBS Debate for Non-Uniform Trees

Extends "How to Have a Sensitive Debate" (arXiv:2610.02557, Li, Xun, Chen, Brown-Cohen)
from uniform depth-`d`, uniform-bound `ρ` trees to arbitrary heterogeneous (non-uniform)
decomposition trees with varying per-node width, depth, and local sensitivity.

## Attribution & Novelty
- **Known in Boolean query complexity**: Composition properties of fractional block sensitivity /
  fractional certificate complexity `C*(f) = fbs(f)` (including weighted composition for composing
  distinct Boolean functions on disjoint inputs) were studied by Tal (2013, ECCC TR12-163 / ITCS 2013)
  and Gilmer–Saks–Srinivasan (2016, Combinatorica, arXiv:1306.0630).
- **New here**:
  1. The **adaptive-budget recursive FBS debate protocol**, where Alice declares positive child
     budgets `w : Fin q → ℝ` (`w i ≥ 1`) alongside child answers `z`, Bob verifies
     `weightedFbsPrimal f z w ≤ B` and samples child `i` with weighted-dual probability
     `p_i = (w_i · t_i) / ∑_j w_j · t_j`, achieving soundness `≥ B⁻¹` and completeness at
     `B = Λ(T)` (the exact recursive weighted-FBS sensitivity of `T`).
  2. The **matching non-uniform lower bound** for arbitrary heterogeneous distinct-leaf trees `T`
     (for both `RandChecker` and `RandInteractiveChecker`), proving distinguishing advantage
     `≤ min 1 (m / Λ(T))` and query complexity `m ≥ (1 - 2ε) · Λ(T)`.
  3. **Concrete strict separation**: an explicit depth-2 asymmetric tree `asymTree` (an `AND₂` root
     combining `MAJ₃` with `ID₁`) with `Λ(asymTree) = 5 / 2 < 4 = ρ_max²`, proving a strict
     quantitative improvement over the uniform `ρ⁻ᵈ` bound.
-/

namespace SensitiveDebate.FBSDebate

open Finset

/-! ### 1. Weighted Fractional Block Sensitivity & Unconditional LP Strong Duality -/

/-- Weighted primal feasibility for `weightedFbsPrimal f z w`:
    `α B ≥ 0` and `∑_{B ∋ i} α B ≤ w i` for each coordinate `i`. -/
def WeightedPrimalFeasible {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) (α : Finset (Fin q) → ℝ) : Prop :=
  (∀ B ∈ sensitiveBlocks f z, 0 ≤ α B) ∧
  (∀ i : Fin q, ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), α B ≤ w i)

/-- Weighted primal fractional block sensitivity. -/
noncomputable def weightedFbsPrimal {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) : ℝ :=
  sSup { v : ℝ | ∃ α, WeightedPrimalFeasible f z w α ∧ v = ∑ B ∈ sensitiveBlocks f z, α B }

/-- Weighted dual fractional block sensitivity (same `DualFeasible`, weighted objective `∑ w_i t_i`). -/
noncomputable def weightedFbsDual {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) : ℝ :=
  sInf { v : ℝ | ∃ t, DualFeasible f z t ∧ v = ∑ i : Fin q, w i * t i }

/-- Pointwise weak duality for weighted FBS. -/
theorem weightedFbs_weak_duality_pointwise {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} {α : Finset (Fin q) → ℝ} {t : Fin q → ℝ}
    (hα : WeightedPrimalFeasible f z w α) (ht : DualFeasible f z t) :
    ∑ B ∈ sensitiveBlocks f z, α B ≤ ∑ i : Fin q, w i * t i := by
  calc
    ∑ B ∈ sensitiveBlocks f z, α B
      ≤ ∑ B ∈ sensitiveBlocks f z, α B * ∑ i ∈ B, t i := by
          refine Finset.sum_le_sum fun B hB => ?_
          have h1 : 1 ≤ ∑ i ∈ B, t i := ht.2 B hB
          nlinarith [hα.1 B hB]
    _ = ∑ B ∈ sensitiveBlocks f z, ∑ i ∈ B, α B * t i :=
          Finset.sum_congr rfl fun B _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin q, ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), α B * t i :=
          sum_filter_mem_comm _ _
    _ = ∑ i : Fin q, (∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), α B) * t i :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ i : Fin q, w i * t i :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hα.2 i) (ht.1 i)

lemma weightedPrimal_zero_feasible {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) :
    WeightedPrimalFeasible f z w (fun _ => 0) :=
  ⟨fun _ _ => le_rfl, fun i => by simpa using hw i⟩

lemma weightedFbsPrimal_set_nonempty {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) :
    { v : ℝ | ∃ α, WeightedPrimalFeasible f z w α ∧ v = ∑ B ∈ sensitiveBlocks f z, α B }.Nonempty :=
  ⟨0, fun _ => 0, weightedPrimal_zero_feasible f z hw, by simp⟩

lemma weightedFbsPrimal_set_bddAbove {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) :
    BddAbove { v : ℝ | ∃ α, WeightedPrimalFeasible f z w α ∧ v = ∑ B ∈ sensitiveBlocks f z, α B } := by
  refine ⟨∑ i : Fin q, w i, ?_⟩
  rintro v ⟨α, hα, rfl⟩
  have h := weightedFbs_weak_duality_pointwise hα (dual_ones_feasible f z)
  simpa using h

lemma weightedFbsDual_set_nonempty {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) :
    { v : ℝ | ∃ t, DualFeasible f z t ∧ v = ∑ i : Fin q, w i * t i }.Nonempty :=
  ⟨∑ i : Fin q, w i, fun _ => 1, dual_ones_feasible f z, by simp⟩

lemma weightedFbsDual_set_bddBelow {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) :
    BddBelow { v : ℝ | ∃ t, DualFeasible f z t ∧ v = ∑ i : Fin q, w i * t i } := by
  refine ⟨0, ?_⟩
  rintro v ⟨t, ht, rfl⟩
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (ht.1 i)

lemma weightedPrimal_le_weightedFbsPrimal {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} {α : Finset (Fin q) → ℝ} (hα : WeightedPrimalFeasible f z w α) :
    ∑ B ∈ sensitiveBlocks f z, α B ≤ weightedFbsPrimal f z w :=
  le_csSup (weightedFbsPrimal_set_bddAbove f z w) ⟨α, hα, rfl⟩

lemma weightedFbsDual_le_dual {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) {t : Fin q → ℝ} (ht : DualFeasible f z t) :
    weightedFbsDual f z w ≤ ∑ i : Fin q, w i * t i :=
  csInf_le (weightedFbsDual_set_bddBelow f z hw) ⟨t, ht, rfl⟩

theorem weightedFbsPrimal_le_weightedFbsDual {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedFbsPrimal f z w ≤ weightedFbsDual f z w := by
  refine csSup_le (weightedFbsPrimal_set_nonempty f z hw) ?_
  rintro v ⟨α, hα, rfl⟩
  refine le_csInf (weightedFbsDual_set_nonempty f z w) ?_
  rintro u ⟨t, ht, rfl⟩
  exact weightedFbs_weak_duality_pointwise hα ht

lemma weightedFbsPrimal_nonneg {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) :
    0 ≤ weightedFbsPrimal f z w := by
  have h := weightedPrimal_le_weightedFbsPrimal (weightedPrimal_zero_feasible f z hw)
  simpa using h

lemma weightedFbsPrimal_eq_zero_of_empty {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} (hw : ∀ i, 0 ≤ w i) (hE : sensitiveBlocks f z = ∅) :
    weightedFbsPrimal f z w = 0 := by
  apply le_antisymm _ (weightedFbsPrimal_nonneg f z hw)
  refine csSup_le (weightedFbsPrimal_set_nonempty f z hw) ?_
  rintro v ⟨α, _, rfl⟩
  simp [hE]

lemma weightedFbsPrimal_ge_min_of_nonempty {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} {c : ℝ} (hc : 0 ≤ c) (hwc : ∀ i, c ≤ w i)
    (hS : (sensitiveBlocks f z).Nonempty) :
    c ≤ weightedFbsPrimal f z w := by
  classical
  obtain ⟨B0, hB0⟩ := hS
  let α : Finset (Fin q) → ℝ := fun B => if B = B0 then c else 0
  have hα : WeightedPrimalFeasible f z w α := by
    refine ⟨fun B _ => by simp only [α]; split_ifs <;> linarith, fun i => ?_⟩
    calc
      ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), α B
        ≤ ∑ B ∈ sensitiveBlocks f z, α B :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun B _ _ => by simp only [α]; split_ifs <;> linarith
      _ = c := by simp [α, hB0]
      _ ≤ w i := hwc i
  have hle := weightedPrimal_le_weightedFbsPrimal hα
  have hsum : ∑ B ∈ sensitiveBlocks f z, α B = c := by simp [α, hB0]
  linarith

lemma weightedFbsPrimal_pos_of_nonempty {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} (hw : ∀ i, 0 < w i) (hS : (sensitiveBlocks f z).Nonempty) :
    0 < weightedFbsPrimal f z w := by
  obtain ⟨B0, hB0⟩ := hS
  obtain ⟨i0, _⟩ := nonempty_of_mem_sensitiveBlocks hB0
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨i0, Finset.mem_univ i0⟩
  obtain ⟨imin, _, hmin⟩ := Finset.exists_min_image Finset.univ w hne
  have hle := weightedFbsPrimal_ge_min_of_nonempty (le_of_lt (hw imin))
    (fun i => hmin i (Finset.mem_univ i)) ⟨B0, hB0⟩
  exact lt_of_lt_of_le (hw imin) hle

lemma weightedFbsPrimal_const_one {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    weightedFbsPrimal f z (fun _ => 1) = fbsPrimal f z := rfl

lemma weightedFbsPrimal_mono {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w1 w2 : Fin q → ℝ} (hw1 : ∀ i, 0 ≤ w1 i) (hle : ∀ i, w1 i ≤ w2 i) :
    weightedFbsPrimal f z w1 ≤ weightedFbsPrimal f z w2 := by
  refine csSup_le (weightedFbsPrimal_set_nonempty f z hw1) ?_
  rintro v ⟨α, hα, rfl⟩
  exact weightedPrimal_le_weightedFbsPrimal
    ⟨hα.1, fun i => le_trans (hα.2 i) (hle i)⟩

lemma weightedFbsPrimal_const_mul {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {c : ℝ} (hc : 0 < c) :
    weightedFbsPrimal f z (fun _ => c) = c * fbsPrimal f z := by
  apply le_antisymm
  · refine csSup_le (weightedFbsPrimal_set_nonempty f z fun _ => le_of_lt hc) ?_
    rintro v ⟨α, hα, rfl⟩
    let α' : Finset (Fin q) → ℝ := fun B => α B / c
    have hα' : PrimalFeasible f z α' := by
      refine ⟨fun B hB => div_nonneg (hα.1 B hB) (le_of_lt hc), fun i => ?_⟩
      simp only [α', ← Finset.sum_div]
      exact (div_le_one hc).mpr (hα.2 i)
    have hle := primal_le_fbsPrimal hα'
    simp only [α', ← Finset.sum_div] at hle
    exact (div_le_iff₀ hc).mp hle |>.trans_eq (mul_comm _ _)
  · rw [← le_div_iff₀' hc]
    refine csSup_le (fbsPrimal_set_nonempty f z) ?_
    rintro v ⟨α, hα, rfl⟩
    rw [le_div_iff₀' hc]
    let α' : Finset (Fin q) → ℝ := fun B => c * α B
    have hα' : WeightedPrimalFeasible f z (fun _ => c) α' := by
      refine ⟨fun B hB => mul_nonneg (le_of_lt hc) (hα.1 B hB), fun i => ?_⟩
      simp only [α', ← Finset.mul_sum]
      calc c * ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), α B
          ≤ c * 1 := mul_le_mul_of_nonneg_left (hα.2 i) (le_of_lt hc)
        _ = c := mul_one c
    have hle := weightedPrimal_le_weightedFbsPrimal hα'
    simpa [α', Finset.mul_sum] using hle

/-! #### Hahn–Banach Strong Duality & Weighted Sampling Lemma -/

private lemma continuousOn_finset_inf'_nu {E ι : Type*} [TopologicalSpace E] [DecidableEq ι]
    (J : Finset ι) (hJ : J.Nonempty) (K : Set E) (L : ι → E → ℝ)
    (hL : ∀ j ∈ J, ContinuousOn (L j) K) :
    ContinuousOn (fun x => J.inf' hJ (fun j => L j x)) K := by
  induction J using Finset.cons_induction with
  | empty => exact absurd hJ Finset.not_nonempty_empty
  | cons a s ha ih =>
    by_cases hs : s.Nonempty
    · have hEq : (fun x => (Finset.cons a s ha).inf' hJ (fun j => L j x)) =
          (fun x => (L a x + s.inf' hs (fun j => L j x) -
            |L a x - s.inf' hs (fun j => L j x)|) / 2) := by
        ext x
        rw [Finset.inf'_cons (f := fun j => L j x) hs]
        cases le_total (L a x) (s.inf' hs (fun j => L j x)) with
        | inl h => rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
        | inr h => rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
      rw [hEq]
      have haCont := hL a (Finset.mem_cons_self a s)
      have hsCont := ih hs fun j hj => hL j (Finset.mem_cons_of_mem hj)
      exact ((haCont.add hsCont).sub (haCont.sub hsCont).abs).div_const 2
    · have hs0 : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
      subst hs0
      have hEq : (fun x => (Finset.cons a ∅ ha).inf' hJ (fun j => L j x)) = L a := by
        ext x; simp
      rw [hEq]
      exact hL a (Finset.mem_cons_self a ∅)

private lemma continuous_weighted_sum_apply {q : ℕ} (s : Finset (Fin q)) (c : Fin q → ℝ) :
    Continuous (fun p : Fin q → ℝ => ∑ i ∈ s, p i * c i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t ha ih =>
    simp_rw [Finset.sum_cons]
    exact ((continuous_apply a).mul continuous_const).add ih

private lemma strongDual_fin_apply_nu {α : Type*} [Fintype α] [DecidableEq α]
    (L : StrongDual ℝ (α → ℝ)) (y : α → ℝ) :
    L y = ∑ j : α, y j * L (Pi.single j 1) := by
  have hy : y = ∑ j : α, y j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- **Weighted Sampling Lemma (exact)**: for positive weights `w > 0` and nonempty sensitive
    blocks, there exists a probability distribution `p : Fin q → ℝ` such that every sensitive
    block `B` satisfies `(weightedFbsPrimal f z w)⁻¹ ≤ ∑ i ∈ B, p i / w i`. -/
theorem exists_weighted_sampling_dist {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 < w i) (hS : (sensitiveBlocks f z).Nonempty) :
    ∃ p : Fin q → ℝ, IsProbDist p ∧
      ∀ B ∈ sensitiveBlocks f z, (weightedFbsPrimal f z w)⁻¹ ≤ ∑ i ∈ B, p i / w i := by
  classical
  set S : Finset (Finset (Fin q)) := sensitiveBlocks f z
  set V : ℝ := weightedFbsPrimal f z w
  have hVpos : 0 < V := weightedFbsPrimal_pos_of_nonempty hw hS
  have ⟨B0, hB0⟩ := hS
  obtain ⟨i0, _⟩ := nonempty_of_mem_sensitiveBlocks hB0
  let Δ : Set (Fin q → ℝ) := { p | IsProbDist p }
  have hΔne : Δ.Nonempty := by
    refine ⟨Pi.single i0 1, fun i => ?_, by simp⟩
    by_cases hi : i = i0
    · subst hi; simp
    · simp [Pi.single_eq_of_ne hi]
  have hΔconv : Convex ℝ Δ := by
    intro p1 hp1 p2 hp2 a b ha hb hab
    refine ⟨fun i => add_nonneg (mul_nonneg ha (hp1.1 i)) (mul_nonneg hb (hp2.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hp1.2, hp2.2]
    linarith
  have hΔcomp : IsCompact Δ := by
    refine IsCompact.of_isClosed_subset
      (isCompact_univ_pi fun (_ : Fin q) => isCompact_Icc (a := (0 : ℝ)) (b := 1)) ?_ ?_
    · have h1 : IsClosed { p : Fin q → ℝ | ∀ i, 0 ≤ p i } := by
        have : { p : Fin q → ℝ | ∀ i, 0 ≤ p i } =
            ⋂ i : Fin q, (fun p : Fin q → ℝ => p i) ⁻¹' Set.Ici 0 := by ext p; simp
        rw [this]
        exact isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)
      have hsumCont : Continuous (fun p : Fin q → ℝ => ∑ i : Fin q, p i) := by
        simpa using continuous_weighted_sum_apply (Finset.univ : Finset (Fin q)) (fun _ => 1)
      have h2 : IsClosed { p : Fin q → ℝ | ∑ i : Fin q, p i = 1 } :=
        isClosed_eq hsumCont continuous_const
      exact h1.inter h2
    · intro p hp i _
      refine ⟨hp.1 i, ?_⟩
      have hle : p i ≤ ∑ j : Fin q, p j :=
        Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      linarith [hp.2]
  let g : (Fin q → ℝ) → ℝ := fun p => S.inf' hS (fun B => ∑ i ∈ B, p i / w i)
  have hgCont : ContinuousOn g Δ :=
    continuousOn_finset_inf'_nu S hS Δ (fun B p => ∑ i ∈ B, p i / w i) fun B _ => by
      have h := (continuous_weighted_sum_apply B (fun i => (w i)⁻¹)).continuousOn (s := Δ)
      simpa [div_eq_mul_inv] using h
  obtain ⟨pStar, hpStarΔ, hpStarMax⟩ := hΔcomp.exists_isMaxOn hΔne hgCont
  refine ⟨pStar, hpStarΔ, ?_⟩
  suffices hmin : V⁻¹ ≤ g pStar by
    intro B hB
    exact le_trans hmin (Finset.inf'_le (f := fun B => ∑ i ∈ B, pStar i / w i) hB)
  by_contra hlt
  push Not at hlt
  have hgStarNonneg : 0 ≤ g pStar :=
    Finset.le_inf' hS _ fun B _ =>
      Finset.sum_nonneg fun i _ => div_nonneg (hpStarΔ.1 i) (le_of_lt (hw i))
  set γ : ℝ := (g pStar + V⁻¹) / 2
  have hγ_gt : g pStar < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < V⁻¹ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  let Sub := { B : Finset (Fin q) // B ∈ S }
  let T : (Fin q → ℝ) → (Sub → ℝ) := fun p B => ∑ i ∈ B.1, p i / w i
  let s : Set (Sub → ℝ) := T '' Δ
  let u : Set (Sub → ℝ) := { y | ∀ B : Sub, γ ≤ y B }
  have hTcont : ContinuousOn T Δ :=
    continuousOn_pi.mpr fun B => by
      have h := (continuous_weighted_sum_apply B.1 (fun i => (w i)⁻¹)).continuousOn (s := Δ)
      simpa [T, div_eq_mul_inv] using h
  have hsComp : IsCompact s := hΔcomp.image_of_continuousOn hTcont
  have hsConv : Convex ℝ s := by
    rintro _ ⟨p1, hp1, rfl⟩ _ ⟨p2, hp2, rfl⟩ a b ha hb hab
    refine ⟨a • p1 + b • p2, hΔconv hp1 hp2 ha hb hab, ?_⟩
    ext B
    simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_div, mul_div_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have huConv : Convex ℝ u := by
    intro y1 hy1 y2 hy2 a b ha hb hab B
    calc
      γ = (a + b) * γ := by rw [hab, one_mul]
      _ = a * γ + b * γ := by ring
      _ ≤ a * y1 B + b * y2 B := add_le_add
        (mul_le_mul_of_nonneg_left (hy1 B) ha) (mul_le_mul_of_nonneg_left (hy2 B) hb)
  have huClosed : IsClosed u := by
    have huEq : u = ⋂ B : Sub, (fun y : Sub → ℝ => y B) ⁻¹' Set.Ici γ := by ext y; simp [u]
    rw [huEq]
    exact isClosed_iInter fun B => isClosed_Ici.preimage (continuous_apply B)
  have hdisj : Disjoint s u := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hpu
    have hγle : γ ≤ g p := Finset.le_inf' hS _ fun B hB => hpu ⟨B, hB⟩
    have hgp : g p ≤ g pStar := hpStarMax hp
    linarith
  obtain ⟨L, a, b, hLa, hab, hLb⟩ :=
    geometric_hahn_banach_compact_closed hsConv hsComp huConv huClosed hdisj
  set c : Sub → ℝ := fun B => L (Pi.single B 1)
  have hc_nonneg : ∀ B : Sub, 0 ≤ c B := by
    intro B
    by_contra hneg
    push Not at hneg
    set y0 : Sub → ℝ := fun _ => γ
    set r : ℝ := (|L y0| + |b| + 1) / (-c B)
    have hrpos : 0 < r := div_pos (by positivity) (neg_pos.mpr hneg)
    have hyr : y0 + r • Pi.single B (1 : ℝ) ∈ u := by
      intro B'
      by_cases hBB : B' = B
      · subst hBB; simp [y0, le_of_lt hrpos]
      · simp [y0, Pi.single_eq_of_ne hBB]
    have hblt := hLb _ hyr
    rw [map_add, map_smul, smul_eq_mul] at hblt
    have hrc : r * c B = -(|L y0| + |b| + 1) := by
      dsimp [r]
      have hne : c B ≠ 0 := ne_of_lt hneg
      field_simp
    have hLabs := le_abs_self (L y0)
    have hbabs := neg_abs_le b
    linarith
  have hy0_mem : (fun _ : Sub => γ) ∈ u := fun _ => le_rfl
  have hLy0 : L (fun _ : Sub => γ) = γ * ∑ B : Sub, c B := by
    rw [strongDual_fin_apply_nu]; simp [c, Finset.mul_sum]
  have hsum_pos : 0 < ∑ B : Sub, c B := by
    have hge : 0 ≤ ∑ B : Sub, c B := Finset.sum_nonneg fun B _ => hc_nonneg B
    rcases lt_or_eq_of_le hge with hpos | hzero
    · exact hpos
    · exfalso
      have hall : ∀ B : Sub, c B = 0 := fun B =>
        (Finset.sum_eq_zero_iff_of_nonneg fun B' _ => hc_nonneg B').mp hzero.symm B (Finset.mem_univ B)
      have h1 : L (T pStar) = 0 := by rw [strongDual_fin_apply_nu]; simp [c, hall]
      have h2 : L (fun _ : Sub => γ) = 0 := by rw [hLy0, ← hzero, mul_zero]
      have h3 := hLa (T pStar) ⟨pStar, hpStarΔ, rfl⟩
      have h4 := hLb (fun _ : Sub => γ) hy0_mem
      linarith
  set M : ℝ := γ * ∑ B : Sub, c B
  have hMpos : 0 < M := mul_pos hγ_pos hsum_pos
  let α : Finset (Fin q) → ℝ := fun B => if hB : B ∈ S then c ⟨B, hB⟩ / M else 0
  have hα : WeightedPrimalFeasible f z w α := by
    refine ⟨fun B hB => ?_, fun i => ?_⟩
    · have hBS : B ∈ S := hB
      simp only [α, hBS, ↓reduceDIte]
      exact div_nonneg (hc_nonneg ⟨B, hBS⟩) (le_of_lt hMpos)
    · have heiΔ : Pi.single i (1 : ℝ) ∈ Δ := by
        refine ⟨fun j => ?_, by simp⟩
        by_cases hj : j = i
        · subst hj; simp
        · simp [Pi.single_eq_of_ne hj]
      have hLi : L (T (Pi.single i 1)) < M := by
        have h1 := hLa (T (Pi.single i 1)) ⟨Pi.single i 1, heiΔ, rfl⟩
        have h2 := hLb (fun _ : Sub => γ) hy0_mem
        linarith [hLy0]
      have hLi_eq : L (T (Pi.single i 1)) =
          (∑ B ∈ S.filter (fun B => i ∈ B), if hB : B ∈ S then c ⟨B, hB⟩ else 0) / w i := by
        rw [strongDual_fin_apply_nu]
        have hTsingle : ∀ B : Sub, T (Pi.single i 1) B = if i ∈ B.1 then (w i)⁻¹ else 0 := by
          intro B
          simp only [T, Pi.single_apply, ite_div, zero_div, Finset.sum_ite_eq']
          split_ifs <;> simp [one_div]
        simp_rw [hTsingle]
        rw [Finset.sum_div]
        trans (∑ B : Sub, if i ∈ B.1 then c B / w i else 0)
        · refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs <;> simp [c, div_eq_inv_mul]
        · rw [Finset.sum_filter]
          rw [← Finset.sum_attach (s := S) (f := fun B =>
            if i ∈ B then (if hB : B ∈ S then c ⟨B, hB⟩ else 0) / w i else 0)]
          refine Finset.sum_congr rfl fun B _ => ?_
          by_cases hi : i ∈ B.1 <;> simp [hi, B.2]
      have hsum_i : ∑ B ∈ S.filter (fun B => i ∈ B), α B =
          (L (T (Pi.single i 1)) * w i) / M := by
        rw [hLi_eq, div_mul_cancel₀ _ (ne_of_gt (hw i)), Finset.sum_div]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBS : B ∈ S := (Finset.mem_filter.mp hB).1
        simp [α, hBS]
      rw [hsum_i, div_le_iff₀ hMpos]
      have := mul_lt_mul_of_pos_right hLi (hw i)
      linarith
  have hsum_α : ∑ B ∈ S, α B = γ⁻¹ := by
    have hattach : ∑ B ∈ S, α B = ∑ B : Sub, c B / M := by
      rw [← Finset.sum_attach (s := S) (f := α)]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp [α, B.2]
    rw [hattach, ← Finset.sum_div]
    dsimp [M]
    have hne : ∑ B : Sub, c B ≠ 0 := ne_of_gt hsum_pos
    have hγne : γ ≠ 0 := ne_of_gt hγ_pos
    field_simp
  have hleV : γ⁻¹ ≤ V := by
    rw [← hsum_α]
    exact weightedPrimal_le_weightedFbsPrimal hα
  have hVlt : V < γ⁻¹ := by
    rw [lt_inv_comm₀ hVpos hγ_pos]
    exact hγ_lt
  linarith

/-- Attainment of an optimal dual solution for weighted FBS. -/
theorem exists_optimal_weighted_dual {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 < w i) :
    ∃ t : Fin q → ℝ, DualFeasible f z t ∧ ∑ i : Fin q, w i * t i = weightedFbsPrimal f z w := by
  by_cases hS : (sensitiveBlocks f z).Nonempty
  · obtain ⟨p, hp, hhit⟩ := exists_weighted_sampling_dist f z hw hS
    have hVpos : 0 < weightedFbsPrimal f z w := weightedFbsPrimal_pos_of_nonempty hw hS
    refine ⟨fun i => weightedFbsPrimal f z w * (p i / w i), ?_, ?_⟩
    · refine ⟨fun i => mul_nonneg (le_of_lt hVpos) (div_nonneg (hp.1 i) (le_of_lt (hw i))),
        fun B hB => ?_⟩
      rw [← Finset.mul_sum]
      calc
        (1 : ℝ) = weightedFbsPrimal f z w * (weightedFbsPrimal f z w)⁻¹ :=
            (mul_inv_cancel₀ (ne_of_gt hVpos)).symm
        _ ≤ weightedFbsPrimal f z w * ∑ i ∈ B, p i / w i :=
            mul_le_mul_of_nonneg_left (hhit B hB) (le_of_lt hVpos)
    · calc
        ∑ i : Fin q, w i * (weightedFbsPrimal f z w * (p i / w i))
          = ∑ i : Fin q, weightedFbsPrimal f z w * p i := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hwi : w i ≠ 0 := ne_of_gt (hw i)
              field_simp
        _ = weightedFbsPrimal f z w * ∑ i : Fin q, p i := (Finset.mul_sum _ _ _).symm
        _ = weightedFbsPrimal f z w := by rw [hp.2, mul_one]
  · have hE : sensitiveBlocks f z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun B hB => by simp [hE] at hB⟩, ?_⟩
    simp [weightedFbsPrimal_eq_zero_of_empty (fun i => le_of_lt (hw i)) hE]

/-- **Exact LP Strong Duality for Weighted FBS**. -/
theorem weightedFbs_strong_duality {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    {w : Fin q → ℝ} (hw : ∀ i, 0 < w i) :
    weightedFbsPrimal f z w = weightedFbsDual f z w := by
  apply le_antisymm (weightedFbsPrimal_le_weightedFbsDual f z fun i => le_of_lt (hw i))
  obtain ⟨t, ht, hsum⟩ := exists_optimal_weighted_dual f z hw
  calc
    weightedFbsDual f z w ≤ ∑ i : Fin q, w i * t i :=
        weightedFbsDual_le_dual (fun i => le_of_lt (hw i)) ht
    _ = weightedFbsPrimal f z w := hsum

/-- **Weighted Light Sensitive Block Lemma** (weighted generalization of Lemma 5.2):
    for any `w > 0`, `0 < weightedFbsPrimal f z w`, and any probability distribution `p`,
    there exists a sensitive block `H` with `∑ i ∈ H, p i / w i ≤ (weightedFbsPrimal f z w)⁻¹`. -/
theorem exists_weighted_light_block {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} (hw : ∀ i, 0 < w i)
    (hR : 0 < weightedFbsPrimal f z w) {p : Fin q → ℝ} (hp : IsProbDist p) :
    ∃ H ∈ sensitiveBlocks f z, ∑ i ∈ H, p i / w i ≤ (weightedFbsPrimal f z w)⁻¹ := by
  classical
  have hS : (sensitiveBlocks f z).Nonempty := by
    by_contra hE
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hE
    linarith [weightedFbsPrimal_eq_zero_of_empty (fun i => le_of_lt (hw i)) hEmpty]
  set S := sensitiveBlocks f z
  set R := weightedFbsPrimal f z w
  obtain ⟨H0, hH0, hmin⟩ := Finset.exists_min_image S (fun H => ∑ i ∈ H, p i / w i) hS
  refine ⟨H0, hH0, ?_⟩
  set m := ∑ i ∈ H0, p i / w i
  by_contra hgt
  push Not at hgt
  have hm_pos : 0 < m := lt_trans (inv_pos.mpr hR) hgt
  have hinv_lt : m⁻¹ < R := by rw [inv_lt_comm₀ hm_pos hR]; exact hgt
  obtain ⟨v, ⟨α, hα, rfl⟩, hv⟩ :=
    exists_lt_of_lt_csSup (weightedFbsPrimal_set_nonempty f z fun i => le_of_lt (hw i)) hinv_lt
  have h1 : (∑ H ∈ S, α H) * m ≤ 1 := by
    calc
      (∑ H ∈ S, α H) * m
        = ∑ H ∈ S, α H * m := Finset.sum_mul _ _ _
      _ ≤ ∑ H ∈ S, α H * ∑ i ∈ H, p i / w i :=
          Finset.sum_le_sum fun H hH => mul_le_mul_of_nonneg_left (hmin H hH) (hα.1 H hH)
      _ = ∑ H ∈ S, ∑ i ∈ H, α H * (p i / w i) :=
          Finset.sum_congr rfl fun H _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin q, ∑ H ∈ S.filter (fun H => i ∈ H), α H * (p i / w i) :=
          sum_filter_mem_comm S (fun H i => α H * (p i / w i))
      _ = ∑ i : Fin q, (∑ H ∈ S.filter (fun H => i ∈ H), α H) * (p i / w i) :=
          Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : Fin q, w i * (p i / w i) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hα.2 i) (div_nonneg (hp.1 i) (le_of_lt (hw i)))
      _ = ∑ i : Fin q, p i :=
          Finset.sum_congr rfl fun i _ => mul_div_cancel₀ (p i) (ne_of_gt (hw i))
      _ = 1 := hp.2
  have h2 : 1 < (∑ H ∈ S, α H) * m := by
    have := mul_lt_mul_of_pos_right hv hm_pos
    rwa [inv_mul_cancel₀ (ne_of_gt hm_pos)] at this
  linarith

/-! ### 2. Adaptive-Budget Recursive FBS Debate Protocol (Upper Bound) -/

/-- Bob's weighted sampling distribution: `p_i = (w_i · t_i) / ∑_j (w_j · t_j)` where `t` is
    an optimal weighted dual solution (with uniform fallback when `sensitiveBlocks f z = ∅`). -/
noncomputable def weightedBobDist {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) : Fin q → ℝ :=
  if h : (∀ i, 0 < w i) ∧ (sensitiveBlocks f z).Nonempty then
    let t := Classical.choose (exists_optimal_weighted_dual f z h.1)
    fun i => (w i * t i) / ∑ j : Fin q, w j * t j
  else
    fun _ => if (0 < q) then (q : ℝ)⁻¹ else 0

lemma weightedBobDist_nonneg {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Fin q → ℝ) (i : Fin q) :
    0 ≤ weightedBobDist f z w i := by
  unfold weightedBobDist
  split_ifs with h hq
  · have ht := Classical.choose_spec (exists_optimal_weighted_dual f z h.1)
    have hsum_pos : 0 < ∑ j : Fin q, w j * Classical.choose (exists_optimal_weighted_dual f z h.1) j := by
      rw [ht.2]
      exact weightedFbsPrimal_pos_of_nonempty h.1 h.2
    exact div_nonneg (mul_nonneg (le_of_lt (h.1 i)) (ht.1.1 i)) (le_of_lt hsum_pos)
  · positivity
  · exact le_rfl

lemma weightedBobDist_hits_sensitive {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Fin q → ℝ} {B_sens : Finset (Fin q)} {B : ℝ}
    (hw : ∀ i, 0 < w i) (hB : B_sens ∈ sensitiveBlocks f z) (hBbound : weightedFbsPrimal f z w ≤ B) :
    B⁻¹ ≤ ∑ i ∈ B_sens, weightedBobDist f z w i / w i := by
  have hS : (sensitiveBlocks f z).Nonempty := ⟨B_sens, hB⟩
  have hcond : (∀ i, 0 < w i) ∧ (sensitiveBlocks f z).Nonempty := ⟨hw, hS⟩
  unfold weightedBobDist
  rw [dite_eq_left_of_eq_true (eq_true hcond)]
  have ht := Classical.choose_spec (exists_optimal_weighted_dual f z hw)
  set t := Classical.choose (exists_optimal_weighted_dual f z hw)
  have hVpos : 0 < weightedFbsPrimal f z w := weightedFbsPrimal_pos_of_nonempty hw hS
  have hsum_eq : ∑ j : Fin q, w j * t j = weightedFbsPrimal f z w := ht.2
  have hsimp : ∑ i ∈ B_sens, (w i * t i / ∑ j : Fin q, w j * t j) / w i =
      (∑ i ∈ B_sens, t i) / weightedFbsPrimal f z w := by
    rw [hsum_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hwi : w i ≠ 0 := ne_of_gt (hw i)
    field_simp
  rw [hsimp]
  calc
    B⁻¹ ≤ (weightedFbsPrimal f z w)⁻¹ := inv_anti₀ hVpos hBbound
    _ = 1 / weightedFbsPrimal f z w := (one_div _).symm
    _ ≤ (∑ i ∈ B_sens, t i) / weightedFbsPrimal f z w :=
        div_le_div_of_nonneg_right (ht.1.2 B_sens hB) (le_of_lt hVpos)

/-- A heterogeneous one-step aggregator allowing arbitrary width `q : ℕ` at each node. -/
structure HeteroAggregator (X : Type*) (L : X → Bool) where
  agg : X → (q : ℕ) → (Fin q → X) → Option ((Fin q → Bool) → Bool)
  sound : ∀ (x : X) (q : ℕ) (y : Fin q → X) (f : (Fin q → Bool) → Bool),
    agg x q y = some f → f (fun i => L (y i)) = L x

/-- An arbitrary finite-depth deterministic adaptive strategy for Alice in the adaptive-budget
    FBS debate protocol (varying width, varying depth across branches, declared child budgets `w`). -/
inductive AdaptiveStrategy (X : Type*) : Type _
  | leaf : AdaptiveStrategy X
  | node (q : ℕ) (y : Fin q → X) (z : Fin q → Bool) (w : Fin q → ℝ)
      (next : Fin q → AdaptiveStrategy X) : AdaptiveStrategy X

/-- Exact probability that Alice loses the adaptive-budget FBS debate starting from problem `x`,
    claimed answer `a`, and budget `B`. -/
noncomputable def adaptiveLossProb {X : Type*} {L : X → Bool} (M : HeteroAggregator X L) :
    X → Bool → ℝ → AdaptiveStrategy X → ℝ
  | x, a, _, .leaf => if a ≠ L x then 1 else 0
  | x, a, B, .node q y z w next =>
      match M.agg x q y with
      | none => 1
      | some f =>
          if f z ≠ a then 1
          else if ¬ (∀ i, 1 ≤ w i) then 1
          else if ¬ (weightedFbsPrimal f z w ≤ B) then 1
          else ∑ i : Fin q, weightedBobDist f z w i * adaptiveLossProb M (y i) (z i) (w i) (next i)

lemma adaptiveLossProb_nonneg {X : Type*} {L : X → Bool} (M : HeteroAggregator X L) :
    ∀ (S : AdaptiveStrategy X) (x : X) (a : Bool) (B : ℝ), 0 ≤ adaptiveLossProb M x a B S
  | .leaf, x, a, _ => by simp only [adaptiveLossProb]; split_ifs <;> norm_num
  | .node q y z w next, x, a, B => by
      simp only [adaptiveLossProb]
      cases M.agg x q y with
      | none => norm_num
      | some f =>
          dsimp only
          by_cases h1 : f z ≠ a
          · simp [h1]
          · by_cases h2 : ∀ i, 1 ≤ w i
            · by_cases h3 : weightedFbsPrimal f z w ≤ B
              · simp [h1, h2, h3]
                exact Finset.sum_nonneg fun i _ =>
                  mul_nonneg (weightedBobDist_nonneg f z w i)
                    (adaptiveLossProb_nonneg M (next i) (y i) (z i) (w i))
              · simp [h1, h2, h3]
            · simp [h1, h2]

/-- **Adaptive-Budget Soundness (generalizing Theorem 4.2)**:
    for any budget `B ≥ 1`, wrong root claim `a ≠ L x`, and arbitrary adaptive strategy `S`
    (of arbitrary heterogeneous shape), Alice loses with probability at least `B⁻¹`. -/
theorem nonUniform_fbs_soundness {X : Type*} {L : X → Bool} (M : HeteroAggregator X L) :
    ∀ (S : AdaptiveStrategy X) (x : X) (a : Bool) {B : ℝ},
      1 ≤ B → a ≠ L x → B⁻¹ ≤ adaptiveLossProb M x a B S
  | .leaf, x, a, B, hB, hne => by
      simp only [adaptiveLossProb, hne, ne_eq, not_false_eq_true, ↓reduceIte]
      exact inv_le_one_of_one_le₀ hB
  | .node q y z w next, x, a, B, hB, hne => by
      have hBinv_le_one : B⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hB
      simp only [adaptiveLossProb]
      cases hacc : M.agg x q y with
      | none => exact hBinv_le_one
      | some f =>
          dsimp only
          by_cases hcons : f z ≠ a
          · rw [ite_eq_left hcons]; exact hBinv_le_one
          · rw [ite_eq_right hcons]
            push Not at hcons
            by_cases hw1 : ¬ (∀ i, 1 ≤ w i)
            · rw [ite_eq_left hw1]; exact hBinv_le_one
            · rw [ite_eq_right hw1]
              push Not at hw1
              by_cases hstab : ¬ (weightedFbsPrimal f z w ≤ B)
              · rw [ite_eq_left hstab]; exact hBinv_le_one
              · rw [ite_eq_right hstab]
                push Not at hstab
                have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le zero_lt_one (hw1 i)
                let g : Fin q → Bool := fun i => L (y i)
                let B_sens : Finset (Fin q) := Finset.univ.filter (fun i => z i ≠ g i)
                have hBsens : B_sens ∈ sensitiveBlocks f z := by
                  rw [mem_sensitiveBlocks, flipBlock_diff]
                  have hfg : f g = L x := M.sound x q y f hacc
                  rw [hfg, hcons]
                  exact hne.symm
                have hhit : B⁻¹ ≤ ∑ i ∈ B_sens, weightedBobDist f z w i / w i :=
                  weightedBobDist_hits_sensitive hwpos hBsens hstab
                calc
                  B⁻¹ ≤ ∑ i ∈ B_sens, weightedBobDist f z w i / w i := hhit
                  _ = ∑ i ∈ B_sens, weightedBobDist f z w i * (w i)⁻¹ :=
                      Finset.sum_congr rfl fun i _ => div_eq_mul_inv _ _
                  _ ≤ ∑ i ∈ B_sens, weightedBobDist f z w i *
                        adaptiveLossProb M (y i) (z i) (w i) (next i) := by
                      refine Finset.sum_le_sum fun i hi => ?_
                      have hzi : z i ≠ L (y i) := (Finset.mem_filter.mp hi).2
                      exact mul_le_mul_of_nonneg_left
                        (nonUniform_fbs_soundness M (next i) (y i) (z i) (hw1 i) hzi)
                        (weightedBobDist_nonneg f z w i)
                  _ ≤ ∑ i : Fin q, weightedBobDist f z w i *
                        adaptiveLossProb M (y i) (z i) (w i) (next i) := by
                      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B_sens) ?_
                      intro i _ _
                      exact mul_nonneg (weightedBobDist_nonneg f z w i)
                        (adaptiveLossProb_nonneg M (next i) (y i) (z i) (w i))

/-- Finite mixed adaptive strategy for Alice. -/
structure MixedAdaptiveStrategy (X : Type*) where
  ι : Type
  [fintype : Fintype ι]
  prob : ι → ℝ
  prob_nonneg : ∀ r : ι, 0 ≤ prob r
  prob_sum : ∑ r : ι, prob r = 1
  strat : ι → AdaptiveStrategy X

attribute [instance] MixedAdaptiveStrategy.fintype

noncomputable def mixedAdaptiveLossProb {X : Type*} {L : X → Bool} (M : HeteroAggregator X L)
    (x : X) (a : Bool) (B : ℝ) (μ : MixedAdaptiveStrategy X) : ℝ :=
  ∑ r : μ.ι, μ.prob r * adaptiveLossProb M x a B (μ.strat r)

/-- **Adaptive-Budget Soundness for mixed strategies**. -/
theorem nonUniform_fbs_soundness_mixed {X : Type*} {L : X → Bool} (M : HeteroAggregator X L)
    (x : X) (a : Bool) {B : ℝ} (hB : 1 ≤ B) (μ : MixedAdaptiveStrategy X) (hne : a ≠ L x) :
    B⁻¹ ≤ mixedAdaptiveLossProb M x a B μ := by
  calc
    B⁻¹ = ∑ r : μ.ι, μ.prob r * B⁻¹ := by rw [← Finset.sum_mul, μ.prob_sum, one_mul]
    _ ≤ ∑ r : μ.ι, μ.prob r * adaptiveLossProb M x a B (μ.strat r) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left (nonUniform_fbs_soundness M (μ.strat r) x a hB hne)
            (μ.prob_nonneg r)
    _ = mixedAdaptiveLossProb M x a B μ := rfl

/-! ### 3. Heterogeneous Visible Trees, Recursive Sensitivity `Λ(T)`, Completeness & Composition -/

/-- An arbitrary heterogeneous (non-uniform) visible tree: each internal node has its own
    width `q : ℕ`, local Boolean aggregator `φ`, and children `Fin q → NonUniformTree Q`. -/
inductive NonUniformTree (Q : Type*) : Type _
  | leaf (query : Q) : NonUniformTree Q
  | node (q : ℕ) (φ : (Fin q → Bool) → Bool) (children : Fin q → NonUniformTree Q) :
      NonUniformTree Q

/-- Bottom-up evaluation of a heterogeneous visible tree under oracle `O`. -/
def NonUniformTree.eval {Q : Type*} (O : Q → Bool) : NonUniformTree Q → Bool
  | .leaf query => O query
  | .node _ φ children => φ (fun i => (children i).eval O)

/-- Total number of leaves in a heterogeneous visible tree. -/
def NonUniformTree.numLeaves {Q : Type*} : NonUniformTree Q → ℕ
  | .leaf _ => 1
  | .node q _ children => ∑ i : Fin q, (children i).numLeaves

/-- Map a leaf index `ℓ : Fin T.numLeaves` to its oracle query string. -/
def NonUniformTree.leafQuery {Q : Type*} : (T : NonUniformTree Q) → Fin T.numLeaves → Q
  | .leaf query, _ => query
  | .node _ _ children, ℓ =>
      let ⟨i, j⟩ := (finSigmaFinEquiv (n := fun i => (children i).numLeaves)).symm ℓ
      (children i).leafQuery j

/-- The collapsed Boolean function `F_T : (Fin T.numLeaves → Bool) → Bool` of `T`. -/
def NonUniformTree.collapsedFn {Q : Type*} :
    (T : NonUniformTree Q) → (Fin T.numLeaves → Bool) → Bool
  | .leaf _, α => α ⟨0, by simp [NonUniformTree.numLeaves]⟩
  | .node _ φ children, α =>
      φ (fun i => (children i).collapsedFn
        (fun j => α (finSigmaFinEquiv (n := fun k => (children k).numLeaves) ⟨i, j⟩)))

@[simp]
lemma NonUniformTree.leafQuery_node_apply {Q : Type*} (q : ℕ) (φ : (Fin q → Bool) → Bool)
    (children : Fin q → NonUniformTree Q) (i : Fin q) (j : Fin (children i).numLeaves) :
    (NonUniformTree.node q φ children).leafQuery
      (finSigmaFinEquiv (n := fun k => (children k).numLeaves) ⟨i, j⟩) =
    (children i).leafQuery j := by
  change (match (finSigmaFinEquiv (n := fun k => (children k).numLeaves)).symm
      (finSigmaFinEquiv (n := fun k => (children k).numLeaves) ⟨i, j⟩) with
    | ⟨i', j'⟩ => (children i').leafQuery j') = (children i).leafQuery j
  rw [Equiv.symm_apply_apply]

lemma NonUniformTree.eval_eq_collapsedFn {Q : Type*} (O : Q → Bool) :
    ∀ (T : NonUniformTree Q), T.eval O = T.collapsedFn (fun ℓ => O (T.leafQuery ℓ))
  | .leaf _ => rfl
  | .node _ φ children => by
      simp only [NonUniformTree.eval, NonUniformTree.collapsedFn]
      congr 1
      ext i
      rw [(children i).eval_eq_collapsedFn O]
      congr 1
      ext j
      simp [NonUniformTree.leafQuery_node_apply]

/-- Exact recursive tree sensitivity `Λ(T)` at oracle `O`:
    `Λ(leaf) = 1`, `Λ(node φ children) = weightedFbsPrimal φ z^u (fun i => Λ(children i))`. -/
noncomputable def NonUniformTree.treeSensitivity {Q : Type*} (O : Q → Bool) :
    NonUniformTree Q → ℝ
  | .leaf _ => 1
  | .node _ φ children =>
      weightedFbsPrimal φ (fun i => (children i).eval O)
        (fun i => (children i).treeSensitivity O)

/-- Every internal node of `T` has at least one sensitive block at the child values induced by `O`. -/
def NonUniformTree.AllSensitive {Q : Type*} (O : Q → Bool) : NonUniformTree Q → Prop
  | .leaf _ => True
  | .node _ φ children =>
      (sensitiveBlocks φ (fun i => (children i).eval O)).Nonempty ∧
      ∀ i, (children i).AllSensitive O

lemma NonUniformTree.one_le_treeSensitivity {Q : Type*} (O : Q → Bool) :
    ∀ (T : NonUniformTree Q), T.AllSensitive O → 1 ≤ T.treeSensitivity O
  | .leaf _, _ => le_rfl
  | .node _ φ children, ⟨hS, hsub⟩ =>
      weightedFbsPrimal_ge_min_of_nonempty zero_le_one
        (fun i => (children i).one_le_treeSensitivity O (hsub i)) hS

lemma NonUniformTree.numLeaves_pos {Q : Type*} (O : Q → Bool) :
    ∀ (T : NonUniformTree Q), T.AllSensitive O → 0 < T.numLeaves
  | .leaf _, _ => Nat.one_pos
  | .node q _ children, ⟨hS, hsub⟩ => by
      obtain ⟨B0, hB0⟩ := hS
      obtain ⟨i0, _⟩ := nonempty_of_mem_sensitiveBlocks hB0
      have hpos : 0 < (children i0).numLeaves := (children i0).numLeaves_pos O (hsub i0)
      have hle : (children i0).numLeaves ≤ ∑ i : Fin q, (children i).numLeaves :=
        Finset.single_le_sum (f := fun i => (children i).numLeaves)
          (fun i _ => Nat.zero_le _) (Finset.mem_univ i0)
      exact lt_of_lt_of_le hpos hle

/-- Heterogeneous decomposition tree for Completeness. -/
inductive HeteroDecompTree {X Q : Type*} (L : X → Bool) (M : HeteroAggregator X L)
    (O : Q → Bool) : X → Type _
  | leaf (x : X) (query : Q) (hO : L x = O query) : HeteroDecompTree L M O x
  | node (x : X) (q : ℕ) (children : Fin q → X) (f : (Fin q → Bool) → Bool)
      (hacc : M.agg x q children = some f)
      (subtrees : ∀ i : Fin q, HeteroDecompTree L M O (children i)) :
      HeteroDecompTree L M O x

def HeteroDecompTree.toVisible {X Q : Type*} {L : X → Bool} {M : HeteroAggregator X L}
    {O : Q → Bool} : ∀ {x : X}, HeteroDecompTree L M O x → NonUniformTree Q
  | _, .leaf _ query _ => .leaf query
  | _, .node _ q _ f _ subtrees => .node q f (fun i => (subtrees i).toVisible)

lemma HeteroDecompTree.toVisible_eval {X Q : Type*} {L : X → Bool} {M : HeteroAggregator X L}
    {O : Q → Bool} : ∀ {x : X} (T : HeteroDecompTree L M O x), T.toVisible.eval O = L x
  | _, .leaf _ _ hO => hO.symm
  | _, .node x q children f hacc subtrees => by
      simp only [HeteroDecompTree.toVisible, NonUniformTree.eval]
      have hsub : (fun i => (subtrees i).toVisible.eval O) = fun i => L (children i) :=
        funext fun i => (subtrees i).toVisible_eval
      rw [hsub]
      exact M.sound x q children f hacc

/-- Honest adaptive-budget strategy derived from a heterogeneous decomposition tree:
    declares child budgets `w i = Λ(subtrees i)`. -/
noncomputable def honestAdaptiveStrategy {X Q : Type*} {L : X → Bool} {M : HeteroAggregator X L}
    {O : Q → Bool} : ∀ {x : X}, HeteroDecompTree L M O x → AdaptiveStrategy X
  | _, .leaf _ _ _ => .leaf
  | _, .node _ q children _ _ subtrees =>
      .node q children (fun i => L (children i))
        (fun i => (subtrees i).toVisible.treeSensitivity O)
        (fun i => honestAdaptiveStrategy (subtrees i))

/-- **Adaptive-Budget Completeness (generalizing Theorem 4.1)**:
    given any `AllSensitive` heterogeneous decomposition tree `T` and any budget
    `B ≥ Λ(T)`, the honest strategy declaring `w i = Λ(T_i)` loses with probability `0`. -/
theorem nonUniform_fbs_completeness {X Q : Type*} {L : X → Bool} {M : HeteroAggregator X L}
    {O : Q → Bool} :
    ∀ {x : X} (T : HeteroDecompTree L M O x),
      T.toVisible.AllSensitive O →
      ∀ {B : ℝ}, T.toVisible.treeSensitivity O ≤ B →
        adaptiveLossProb M x (L x) B (honestAdaptiveStrategy T) = 0
  | _, .leaf _ _ _, _, _, _ => by simp [honestAdaptiveStrategy, adaptiveLossProb]
  | _, .node x q children f hacc subtrees, hSens, B, hB => by
      obtain ⟨_, hsubSens⟩ := hSens
      simp only [honestAdaptiveStrategy, adaptiveLossProb, hacc]
      have hcons : f (fun i => L (children i)) = L x := M.sound x q children f hacc
      have hw1 : ∀ i, 1 ≤ (subtrees i).toVisible.treeSensitivity O :=
        fun i => (subtrees i).toVisible.one_le_treeSensitivity O (hsubSens i)
      have hsub_eval : (fun i => (subtrees i).toVisible.eval O) = fun i => L (children i) :=
        funext fun i => (subtrees i).toVisible_eval
      have hstab : weightedFbsPrimal f (fun i => L (children i))
          (fun i => (subtrees i).toVisible.treeSensitivity O) ≤ B := by
        simpa [HeteroDecompTree.toVisible, NonUniformTree.treeSensitivity, hsub_eval] using hB
      simp [hcons, hw1, hstab]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [nonUniform_fbs_completeness (subtrees i) (hsubSens i) le_rfl, mul_zero]

/-- **Uniform recovery**: embedding a uniform depth-`d` `VisibleTree` into `NonUniformTree`. -/
def VisibleTree.toNonUniform {Q : Type*} {q : ℕ} :
    ∀ {d : ℕ}, VisibleTree Q q d → NonUniformTree Q
  | 0, .leaf query => .leaf query
  | _ + 1, .node φ children => .node q φ (fun i => (children i).toNonUniform)

lemma VisibleTree.toNonUniform_eval {Q : Type*} {q : ℕ} (O : Q → Bool) :
    ∀ {d : ℕ} (T : VisibleTree Q q d), T.toNonUniform.eval O = T.eval O
  | 0, .leaf _ => rfl
  | _ + 1, .node φ children => by
      simp only [VisibleTree.toNonUniform, NonUniformTree.eval, VisibleTree.eval]
      congr 1; ext i; exact (children i).toNonUniform_eval O

/-- Every internal node of a uniform `VisibleTree` has local `fbs ≤ ρ`. -/
def VisibleTree.LocalFBSAtMost {Q : Type*} {q : ℕ} (O : Q → Bool) (ρ : ℝ) :
    ∀ {d : ℕ}, VisibleTree Q q d → Prop
  | 0, .leaf _ => True
  | _ + 1, .node φ children =>
      fbsPrimal φ (fun i => (children i).eval O) ≤ ρ ∧
      ∀ i : Fin q, (children i).LocalFBSAtMost O ρ

/-- On a uniform depth-`d` tree with all local `fbs ≤ ρ` (`1 ≤ ρ`), `Λ(T) ≤ ρ ^ d`. -/
theorem treeSensitivity_le_pow_of_uniform {Q : Type*} {q : ℕ} (O : Q → Bool) {ρ : ℝ}
    (hρ : 1 ≤ ρ) :
    ∀ {d : ℕ} (T : VisibleTree Q q d),
      T.toNonUniform.AllSensitive O → T.LocalFBSAtMost O ρ →
      T.toNonUniform.treeSensitivity O ≤ ρ ^ d
  | 0, .leaf _, _, _ => by simp [VisibleTree.toNonUniform, NonUniformTree.treeSensitivity]
  | d + 1, .node φ children, ⟨_, hsubSens⟩, ⟨hφ, hsubMax⟩ => by
      have hρpos : 0 < ρ := by linarith
      have hρdpos : 0 < ρ ^ d := pow_pos hρpos d
      simp only [VisibleTree.toNonUniform, NonUniformTree.treeSensitivity]
      have heval : (fun i => (children i).toNonUniform.eval O) = fun i => (children i).eval O :=
        funext fun i => (children i).toNonUniform_eval O
      rw [heval]
      calc
        weightedFbsPrimal φ (fun i => (children i).eval O)
            (fun i => (children i).toNonUniform.treeSensitivity O)
          ≤ weightedFbsPrimal φ (fun i => (children i).eval O) (fun _ => ρ ^ d) :=
              weightedFbsPrimal_mono φ _
                (fun i => le_trans zero_le_one ((children i).toNonUniform.one_le_treeSensitivity O (hsubSens i)))
                (fun i => treeSensitivity_le_pow_of_uniform O hρ (children i) (hsubSens i) (hsubMax i))
        _ = ρ ^ d * fbsPrimal φ (fun i => (children i).eval O) :=
              weightedFbsPrimal_const_mul φ _ hρdpos
        _ ≤ ρ ^ d * ρ := mul_le_mul_of_nonneg_left hφ (le_of_lt hρdpos)
        _ = ρ ^ (d + 1) := (pow_succ ρ d).symm

/-! ### 4. Weighted Tree Composition & Matching Non-Uniform Lower Bound -/

/-- Inductive core of weighted tree composition: every distribution `p` on `Fin T.numLeaves`
    admits a sensitive block of `T.collapsedFn` of `p`-mass at most `(Λ(T))⁻¹`. -/
lemma exists_light_block_nonUniform {Q : Type*} (O : Q → Bool) :
    ∀ (T : NonUniformTree Q), T.AllSensitive O →
      ∀ (p : Fin T.numLeaves → ℝ), IsProbDist p →
        ∃ H ∈ sensitiveBlocks T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)),
          ∑ ℓ ∈ H, p ℓ ≤ (T.treeSensitivity O)⁻¹
  | .leaf query, _, p, hp => by
      refine ⟨Finset.univ, ?_, ?_⟩
      · refine mem_sensitiveBlocks.mpr ?_
        simp only [NonUniformTree.collapsedFn, NonUniformTree.leafQuery, flipBlock,
          Finset.mem_univ, ↓reduceIte]
        cases O query <;> simp
      · simp only [NonUniformTree.treeSensitivity, inv_one]
        exact le_of_eq hp.2
  | .node q φ children, ⟨hSroot, hsubSens⟩, p, hp => by
      classical
      let e := finSigmaFinEquiv (n := fun i : Fin q => (children i).numLeaves)
      let w : Fin q → ℝ := fun i => (children i).treeSensitivity O
      have hw1 : ∀ i, 1 ≤ w i := fun i => (children i).one_le_treeSensitivity O (hsubSens i)
      have hwpos : ∀ i, 0 < w i := fun i => lt_of_lt_of_le zero_lt_one (hw1 i)
      have hRpos : 0 < weightedFbsPrimal φ (fun i => (children i).eval O) w :=
        weightedFbsPrimal_pos_of_nonempty hwpos hSroot
      -- Marginal distribution p_bar on Fin q
      let p_bar : Fin q → ℝ := fun i => ∑ j : Fin (children i).numLeaves, p (e ⟨i, j⟩)
      have hp_bar : IsProbDist p_bar := by
        refine ⟨fun i => Finset.sum_nonneg fun j _ => hp.1 _, ?_⟩
        calc
          ∑ i : Fin q, ∑ j : Fin (children i).numLeaves, p (e ⟨i, j⟩)
            = ∑ x : (Σ i : Fin q, Fin (children i).numLeaves), p (e x) :=
                (Fintype.sum_sigma (fun x : Σ i : Fin q, Fin (children i).numLeaves => p (e x))).symm
          _ = ∑ ℓ : Fin (NonUniformTree.node q φ children).numLeaves, p ℓ :=
                Equiv.sum_comp e p
          _ = 1 := hp.2
      -- Apply weighted Lemma 5.2 at the root
      obtain ⟨J, hJ, hJmass⟩ := exists_weighted_light_block hwpos hRpos hp_bar
      -- Apply IH to each child i
      have hsub_exists : ∀ i : Fin q,
          ∃ Hi ∈ sensitiveBlocks (children i).collapsedFn (fun j => O ((children i).leafQuery j)),
            ∑ j ∈ Hi, p (e ⟨i, j⟩) ≤ p_bar i / w i := by
        intro i
        have hnpos : 0 < (children i).numLeaves := (children i).numLeaves_pos O (hsubSens i)
        let p_cond : Fin (children i).numLeaves → ℝ :=
          if p_bar i = 0 then
            fun j => if j = ⟨0, hnpos⟩ then 1 else 0
          else
            fun j => p (e ⟨i, j⟩) / p_bar i
        have hp_cond : IsProbDist p_cond := by
          by_cases h0 : p_bar i = 0
          · refine ⟨fun j => by simp only [p_cond, h0, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
            simp [p_cond, h0]
          · simp only [p_cond, h0, ↓reduceIte]
            have hpos : 0 < p_bar i := lt_of_le_of_ne (hp_bar.1 i) (Ne.symm h0)
            refine ⟨fun j => div_nonneg (hp.1 _) (le_of_lt hpos), ?_⟩
            rw [← Finset.sum_div, div_self h0]
        obtain ⟨Hi, hHi, hHimass⟩ :=
          exists_light_block_nonUniform O (children i) (hsubSens i) p_cond hp_cond
        refine ⟨Hi, hHi, ?_⟩
        by_cases h0 : p_bar i = 0
        · have hall0 : ∀ j : Fin (children i).numLeaves, p (e ⟨i, j⟩) = 0 := fun j =>
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hp.1 _).mp h0 j (Finset.mem_univ j)
          simp [h0, hall0]
        · have hpos : 0 < p_bar i := lt_of_le_of_ne (hp_bar.1 i) (Ne.symm h0)
          simp only [p_cond, h0, ↓reduceIte] at hHimass
          rw [← Finset.sum_div, div_le_iff₀ hpos] at hHimass
          simpa [div_eq_inv_mul, w] using hHimass
      choose Hi hHi_sens hHi_mass using hsub_exists
      let emb : ∀ i : Fin q, Fin (children i).numLeaves ↪ Fin (∑ k : Fin q, (children k).numLeaves) :=
        fun i => ⟨fun j => e ⟨i, j⟩, fun j1 j2 h => by
          have h' : (⟨i, j1⟩ : Σ k : Fin q, Fin (children k).numLeaves) = ⟨i, j2⟩ := e.injective h
          exact eq_of_heq (Sigma.mk.inj_iff.mp h').2⟩
      have hdisj : Set.PairwiseDisjoint (J : Set (Fin q)) fun i => (Hi i).map (emb i) := by
        intro i1 _ i2 _ hne
        refine Finset.disjoint_left.mpr fun ℓ h1 h2 => ?_
        simp only [Finset.mem_map, emb] at h1 h2
        rcases h1 with ⟨j1, _, rfl⟩
        rcases h2 with ⟨j2, _, heq⟩
        have h' := Sigma.mk.inj_iff.mp (e.injective heq)
        exact hne h'.1.symm
      let H : Finset (Fin (∑ k : Fin q, (children k).numLeaves)) :=
        J.disjiUnion (fun i => (Hi i).map (emb i)) hdisj
      have hmemH : ∀ i j, e ⟨i, j⟩ ∈ H ↔ i ∈ J ∧ j ∈ Hi i := by
        intro i j
        dsimp only [H]
        rw [Finset.mem_disjiUnion]
        simp only [Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨i', hi', j', hj', heq⟩
          have h' : (⟨i', j'⟩ : Σ k : Fin q, Fin (children k).numLeaves) = ⟨i, j⟩ := e.injective heq
          rcases Sigma.mk.inj_iff.mp h' with ⟨rfl, hj⟩
          cases eq_of_heq hj
          exact ⟨hi', hj'⟩
        · rintro ⟨hi, hj⟩
          exact ⟨i, hi, j, hj, rfl⟩
      refine ⟨H, ?_, ?_⟩
      · refine mem_sensitiveBlocks.mpr ?_
        have hchild_flip :
            (fun i => (children i).collapsedFn
              (fun j => flipBlock (fun ℓ => O ((NonUniformTree.node q φ children).leafQuery ℓ)) H
                (e ⟨i, j⟩))) =
            flipBlock (fun i => (children i).eval O) J := by
          ext i
          by_cases hi : i ∈ J
          · have hfl :
                (fun j => flipBlock (fun ℓ => O ((NonUniformTree.node q φ children).leafQuery ℓ)) H
                  (e ⟨i, j⟩)) =
                flipBlock (fun j => O ((children i).leafQuery j)) (Hi i) := by
              ext j
              dsimp only [flipBlock]
              split_ifs with h1 h2 h2
              · dsimp only [e]; rw [NonUniformTree.leafQuery_node_apply]
              · exact absurd ((hmemH i j).mp h1).2 h2
              · exact absurd ((hmemH i j).mpr ⟨hi, h2⟩) h1
              · dsimp only [e]; rw [NonUniformTree.leafQuery_node_apply]
            rw [hfl]
            have hsens_i := mem_sensitiveBlocks.mp (hHi_sens i)
            rw [← (children i).eval_eq_collapsedFn O] at hsens_i
            simp only [flipBlock, hi, ↓reduceIte]
            cases hc1 : (children i).collapsedFn (flipBlock (fun j => O ((children i).leafQuery j)) (Hi i)) <;>
              cases hc2 : (children i).eval O <;> simp_all
          · have hfl :
                (fun j => flipBlock (fun ℓ => O ((NonUniformTree.node q φ children).leafQuery ℓ)) H
                  (e ⟨i, j⟩)) =
                fun j => O ((children i).leafQuery j) := by
              ext j
              dsimp only [flipBlock]
              split_ifs with h1
              · exact absurd ((hmemH i j).mp h1).1 hi
              · dsimp only [e]; rw [NonUniformTree.leafQuery_node_apply]
            rw [hfl, ← (children i).eval_eq_collapsedFn O]
            simp [flipBlock, hi]
        have hroot_eval :
            (NonUniformTree.node q φ children).collapsedFn
              (fun ℓ => O ((NonUniformTree.node q φ children).leafQuery ℓ)) =
            φ (fun i => (children i).eval O) := by
          rw [← (NonUniformTree.node q φ children).eval_eq_collapsedFn O]
          rfl
        rw [hroot_eval]
        simp only [NonUniformTree.collapsedFn]
        rw [hchild_flip]
        exact mem_sensitiveBlocks.mp hJ
      · have hsumH : ∑ ℓ ∈ H, p ℓ = ∑ i ∈ J, ∑ j ∈ Hi i, p (e ⟨i, j⟩) := by
          trans (∑ i ∈ J, ∑ ℓ ∈ (Hi i).map (emb i), p ℓ)
          · exact Finset.sum_disjiUnion J (fun i => (Hi i).map (emb i)) hdisj
          · refine Finset.sum_congr rfl fun i _ => ?_
            exact Finset.sum_map (Hi i) (emb i) (fun ℓ : Fin (∑ k : Fin q, (children k).numLeaves) => p ℓ)
        refine le_trans (le_of_eq hsumH) ?_
        calc
          ∑ i ∈ J, ∑ j ∈ Hi i, p (e ⟨i, j⟩)
            ≤ ∑ i ∈ J, p_bar i / w i := Finset.sum_le_sum fun i _ => hHi_mass i
          _ ≤ (weightedFbsPrimal φ (fun i => (children i).eval O) w)⁻¹ := hJmass

/-- **Weighted Tree Composition Lemma (generalizing Lemma 5.4)**:
    for every `AllSensitive` heterogeneous tree `T`,
    `Λ(T) ≤ fbsPrimal T.collapsedFn (fun ℓ => O (T.leafQuery ℓ))`. -/
theorem nonUniform_tree_composition_lower_bound {Q : Type*} (O : Q → Bool)
    (T : NonUniformTree Q) (hSens : T.AllSensitive O) :
    T.treeSensitivity O ≤ fbsPrimal T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)) := by
  have hnpos : 0 < T.numLeaves := T.numLeaves_pos O hSens
  have hS : (sensitiveBlocks T.collapsedFn (fun ℓ => O (T.leafQuery ℓ))).Nonempty := by
    let p0 : Fin T.numLeaves → ℝ := fun ℓ => if ℓ = ⟨0, hnpos⟩ then 1 else 0
    have hp0 : IsProbDist p0 :=
      ⟨fun _ => by dsimp only [p0]; split_ifs <;> norm_num, by simp [p0]⟩
    obtain ⟨H, hH, _⟩ := exists_light_block_nonUniform O T hSens p0 hp0
    exact ⟨H, hH⟩
  obtain ⟨pStar, hpStar, hhit⟩ :=
    exists_sampling_dist_exact T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)) hS
  obtain ⟨H, hH, hmass⟩ := exists_light_block_nonUniform O T hSens pStar hpStar
  have hVpos : 0 < fbsPrimal T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)) :=
    lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
  have hΛpos : 0 < T.treeSensitivity O :=
    lt_of_lt_of_le zero_lt_one (T.one_le_treeSensitivity O hSens)
  exact (inv_le_inv₀ hVpos hΛpos).mp (le_trans (hhit H hH) hmass)

/-- Expected distinct leaf queries on a `NonUniformTree` is at most `m`. -/
lemma RandChecker.sum_nonUniform_queryProb_le {Q : Type*} [DecidableEq Q] {m : ℕ}
    (V : RandChecker Q m) (T : NonUniformTree Q) (hinj : Function.Injective T.leafQuery)
    (O : Q → Bool) :
    ∑ ℓ : Fin T.numLeaves, V.queryProb O (T.leafQuery ℓ) ≤ (m : ℝ) := by
  classical
  calc
    ∑ ℓ : Fin T.numLeaves, V.queryProb O (T.leafQuery ℓ)
      = ∑ r : V.ι, ∑ ℓ : Fin T.numLeaves,
          if T.leafQuery ℓ ∈ (V.det r).queriedSet O then V.prob r else 0 := Finset.sum_comm
    _ = ∑ r : V.ι,
          ((Finset.univ.filter fun ℓ : Fin T.numLeaves =>
              T.leafQuery ℓ ∈ (V.det r).queriedSet O).card : ℝ) * V.prob r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r : V.ι, (m : ℝ) * V.prob r := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (V.prob_nonneg r)
          have hcard :
              (Finset.univ.filter fun ℓ : Fin T.numLeaves =>
                T.leafQuery ℓ ∈ (V.det r).queriedSet O).card ≤ m := by
            calc
              (Finset.univ.filter fun ℓ : Fin T.numLeaves =>
                T.leafQuery ℓ ∈ (V.det r).queriedSet O).card
                = ((Finset.univ.filter fun ℓ : Fin T.numLeaves =>
                    T.leafQuery ℓ ∈ (V.det r).queriedSet O).image T.leafQuery).card :=
                    (Finset.card_image_of_injective _ hinj).symm
              _ ≤ ((V.det r).queriedSet O).card := by
                    refine Finset.card_le_card fun s hs => ?_
                    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hs
                    exact (Finset.mem_filter.mp hℓ).2
              _ ≤ m := (V.det r).card_queriedSet_le O
          exact_mod_cast hcard
    _ = (m : ℝ) * ∑ r : V.ι, V.prob r := (Finset.mul_sum _ _ _).symm
    _ = (m : ℝ) := by rw [V.prob_sum, mul_one]

/-- Coupling + union bound on a `NonUniformTree`. -/
lemma RandChecker.abs_acceptProb_sub_le_nonUniform {Q : Type*} [DecidableEq Q] {m : ℕ}
    (V : RandChecker Q m) (T : NonUniformTree Q) (H : Finset (Fin T.numLeaves))
    {O1 O2 : Q → Bool}
    (hagree : ∀ s : Q, (∀ ℓ ∈ H, T.leafQuery ℓ ≠ s) → O1 s = O2 s) :
    |V.acceptProb O1 - V.acceptProb O2| ≤ ∑ ℓ ∈ H, V.queryProb O1 (T.leafQuery ℓ) := by
  classical
  have hdiff :
      V.acceptProb O1 - V.acceptProb O2 =
        ∑ r : V.ι,
          ((if (V.det r).run O1 = true then V.prob r else 0) -
           (if (V.det r).run O2 = true then V.prob r else 0)) := by
    simp only [RandChecker.acceptProb, Finset.sum_sub_distrib]
  rw [hdiff]
  calc
    |∑ r : V.ι,
        ((if (V.det r).run O1 = true then V.prob r else 0) -
         (if (V.det r).run O2 = true then V.prob r else 0))|
      ≤ ∑ r : V.ι,
          |(if (V.det r).run O1 = true then V.prob r else 0) -
           (if (V.det r).run O2 = true then V.prob r else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : V.ι, ∑ ℓ ∈ H,
          if T.leafQuery ℓ ∈ (V.det r).queriedSet O1 then V.prob r else 0 := by
          refine Finset.sum_le_sum fun r _ => ?_
          by_cases hrun : (V.det r).run O1 = (V.det r).run O2
          · rw [hrun, sub_self, abs_zero]
            exact Finset.sum_nonneg fun ℓ _ => by split_ifs <;> [exact V.prob_nonneg r; exact le_rfl]
          · have hex : ∃ ℓ ∈ H, T.leafQuery ℓ ∈ (V.det r).queriedSet O1 := by
              by_contra hno
              push Not at hno
              have hEq := (V.det r).run_eq_of_agree_on_queried (O1 := O1) (O2 := O2) fun s hs =>
                hagree s fun ℓ hℓ hEq => hno ℓ hℓ (hEq.symm ▸ hs)
              exact hrun hEq
            obtain ⟨ℓ0, hℓ0, hq0⟩ := hex
            have hterm_le :
                |(if (V.det r).run O1 = true then V.prob r else 0) -
                 (if (V.det r).run O2 = true then V.prob r else 0)| ≤ V.prob r := by
              have hp := V.prob_nonneg r
              split_ifs <;> simp [hp, abs_of_nonneg hp]
            calc
              |(if (V.det r).run O1 = true then V.prob r else 0) -
               (if (V.det r).run O2 = true then V.prob r else 0)|
                ≤ V.prob r := hterm_le
              _ = if T.leafQuery ℓ0 ∈ (V.det r).queriedSet O1 then V.prob r else 0 := by
                    simp [hq0]
              _ ≤ ∑ ℓ ∈ H, if T.leafQuery ℓ ∈ (V.det r).queriedSet O1 then V.prob r else 0 :=
                    Finset.single_le_sum
                      (f := fun ℓ => if T.leafQuery ℓ ∈ (V.det r).queriedSet O1 then V.prob r else 0)
                      (fun ℓ _ => by split_ifs <;> [exact V.prob_nonneg r; exact le_rfl]) hℓ0
    _ = ∑ ℓ ∈ H, V.queryProb O1 (T.leafQuery ℓ) := Finset.sum_comm

/-- **Matching Non-Uniform Lower Bound (generalizing Theorem 5.1)**:
    for every `AllSensitive` distinct-leaf heterogeneous tree `T` and every `m`-query
    adaptive randomized checker `V`, some root-flipping oracle `O_N` limits distinguishing
    advantage to `≤ min 1 ((m : ℝ) / T.treeSensitivity O_Y)`. -/
theorem nonUniform_fbs_lower_bound {Q : Type*} [DecidableEq Q] {m : ℕ}
    (T : NonUniformTree Q) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) (hSens : T.AllSensitive O_Y)
    (V : RandChecker Q m) :
    ∃ O_N : Q → Bool,
      T.eval O_N ≠ T.eval O_Y ∧
      |V.acceptProb O_Y - V.acceptProb O_N| ≤ min 1 ((m : ℝ) / T.treeSensitivity O_Y) := by
  classical
  set α_Y : Fin T.numLeaves → Bool := fun ℓ => O_Y (T.leafQuery ℓ)
  set Λ : ℝ := T.treeSensitivity O_Y
  have hΛpos : 0 < Λ := lt_of_lt_of_le zero_lt_one (T.one_le_treeSensitivity O_Y hSens)
  set Γ : ℝ := ∑ ℓ : Fin T.numLeaves, V.queryProb O_Y (T.leafQuery ℓ)
  have hΓ_nonneg : 0 ≤ Γ := Finset.sum_nonneg fun ℓ _ => V.queryProb_nonneg O_Y _
  have hΓ_le_m : Γ ≤ (m : ℝ) := V.sum_nonUniform_queryProb_le T hinj O_Y
  have hH_exists : ∃ H ∈ sensitiveBlocks T.collapsedFn α_Y,
      ∑ ℓ ∈ H, V.queryProb O_Y (T.leafQuery ℓ) ≤ (m : ℝ) / Λ := by
    by_cases hΓ0 : Γ = 0
    · have hnpos := T.numLeaves_pos O_Y hSens
      let p0 : Fin T.numLeaves → ℝ := fun ℓ => if ℓ = ⟨0, hnpos⟩ then 1 else 0
      have hp0 : IsProbDist p0 :=
        ⟨fun _ => by dsimp only [p0]; split_ifs <;> norm_num, by simp [p0]⟩
      obtain ⟨H, hH, _⟩ := exists_light_block_nonUniform O_Y T hSens p0 hp0
      have hall0 : ∀ ℓ : Fin T.numLeaves, V.queryProb O_Y (T.leafQuery ℓ) = 0 := fun ℓ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => V.queryProb_nonneg O_Y _).mp hΓ0 ℓ
          (Finset.mem_univ ℓ)
      refine ⟨H, hH, ?_⟩
      simp only [hall0, Finset.sum_const_zero]
      exact div_nonneg (Nat.cast_nonneg m) (le_of_lt hΛpos)
    · have hΓ_pos : 0 < Γ := lt_of_le_of_ne hΓ_nonneg (Ne.symm hΓ0)
      let p : Fin T.numLeaves → ℝ := fun ℓ => V.queryProb O_Y (T.leafQuery ℓ) / Γ
      have hp : IsProbDist p := by
        refine ⟨fun ℓ => div_nonneg (V.queryProb_nonneg O_Y _) (le_of_lt hΓ_pos), ?_⟩
        simp only [p, ← Finset.sum_div]
        exact div_self hΓ0
      obtain ⟨H, hH, hHmass⟩ := exists_light_block_nonUniform O_Y T hSens p hp
      refine ⟨H, hH, ?_⟩
      simp only [p, ← Finset.sum_div] at hHmass
      rw [div_le_iff₀ hΓ_pos] at hHmass
      calc
        ∑ ℓ ∈ H, V.queryProb O_Y (T.leafQuery ℓ)
          ≤ Λ⁻¹ * Γ := hHmass
        _ = Γ / Λ := by rw [div_eq_inv_mul]
        _ ≤ (m : ℝ) / Λ := div_le_div_of_nonneg_right hΓ_le_m (le_of_lt hΛpos)
  obtain ⟨H, hH, hHbound⟩ := hH_exists
  let O_N : Q → Bool := fun s => if s ∈ H.image T.leafQuery then !(O_Y s) else O_Y s
  refine ⟨O_N, ?_, ?_⟩
  · rw [T.eval_eq_collapsedFn O_N, T.eval_eq_collapsedFn O_Y]
    have hαN : (fun ℓ => O_N (T.leafQuery ℓ)) = flipBlock α_Y H := by
      ext ℓ
      simp only [O_N, α_Y, flipBlock]
      by_cases hℓ : ℓ ∈ H
      · have hmem : T.leafQuery ℓ ∈ H.image T.leafQuery := Finset.mem_image_of_mem _ hℓ
        simp [hℓ, hmem]
      · have hnot : T.leafQuery ℓ ∉ H.image T.leafQuery := by
          intro hm
          obtain ⟨ℓ', hℓ', heq⟩ := Finset.mem_image.mp hm
          exact hℓ (hinj heq ▸ hℓ')
        simp [hℓ, hnot]
    rw [hαN]
    exact mem_sensitiveBlocks.mp hH
  · refine le_min ?_ ?_
    · have hY0 := V.acceptProb_nonneg O_Y
      have hY1 := V.acceptProb_le_one O_Y
      have hN0 := V.acceptProb_nonneg O_N
      have hN1 := V.acceptProb_le_one O_N
      rw [abs_le]; constructor <;> linarith
    · have hagree : ∀ s : Q, (∀ ℓ ∈ H, T.leafQuery ℓ ≠ s) → O_Y s = O_N s := by
        intro s hs
        have hnot : s ∉ H.image T.leafQuery := by
          intro hm
          obtain ⟨ℓ, hℓ, heq⟩ := Finset.mem_image.mp hm
          exact hs ℓ hℓ heq
        simp only [O_N, hnot, ↓reduceIte]
      exact le_trans (V.abs_acceptProb_sub_le_nonUniform T H hagree) hHbound

/-- **Interactive Non-Uniform Lower Bound**: lifts `nonUniform_fbs_lower_bound` directly to
    `RandInteractiveChecker Q Msg m` via `V.compile A`. -/
theorem nonUniform_fbs_interactive_lower_bound {Q Msg : Type*} [DecidableEq Q] {m : ℕ}
    (T : NonUniformTree Q) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) (hSens : T.AllSensitive O_Y)
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg) :
    ∃ O_N : Q → Bool,
      T.eval O_N ≠ T.eval O_Y ∧
      |V.acceptProb A O_Y - V.acceptProb A O_N| ≤ min 1 ((m : ℝ) / T.treeSensitivity O_Y) := by
  obtain ⟨O_N, hflip, hadv⟩ := nonUniform_fbs_lower_bound T hinj O_Y hSens (V.compile A)
  rw [V.compile_acceptProb, V.compile_acceptProb] at hadv
  exact ⟨O_N, hflip, hadv⟩

/-- **Query-Complexity Corollary for Non-Uniform Interactive Checkers**:
    if `V` talking to `A` outputs `T.eval O` with probability `≥ 1 - ε` under every oracle,
    then `(1 - 2 * ε) * T.treeSensitivity O_Y ≤ (m : ℝ)`. -/
theorem nonUniform_fbs_interactive_query_lower_bound {Q Msg : Type*} [DecidableEq Q] {m : ℕ}
    (T : NonUniformTree Q) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) {ε : ℝ} (hSens : T.AllSensitive O_Y)
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg)
    (hacc : ∀ O : Q → Bool,
      1 - ε ≤ ∑ r : V.ι, if (V.det r).runWith A [] O = T.eval O then V.prob r else 0) :
    (1 - 2 * ε) * T.treeSensitivity O_Y ≤ (m : ℝ) := by
  obtain ⟨O_N, hflip, hadv⟩ := nonUniform_fbs_interactive_lower_bound T hinj O_Y hSens V A
  have hadv' : |V.acceptProb A O_Y - V.acceptProb A O_N| ≤ (m : ℝ) / T.treeSensitivity O_Y :=
    le_trans hadv (min_le_right _ _)
  have hsum_compl : ∀ O : Q → Bool,
      (∑ r : V.ι, if (V.det r).runWith A [] O = false then V.prob r else 0) =
      1 - V.acceptProb A O := by
    intro O
    have hsplit :
        (∑ r : V.ι, if (V.det r).runWith A [] O = true then V.prob r else 0) +
        (∑ r : V.ι, if (V.det r).runWith A [] O = false then V.prob r else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans (∑ r : V.ι, V.prob r)
      · refine Finset.sum_congr rfl fun r _ => ?_
        cases (V.det r).runWith A [] O <;> simp
      · exact V.prob_sum
    simp only [RandInteractiveChecker.acceptProb]
    linarith
  have hgap : 1 - 2 * ε ≤ |V.acceptProb A O_Y - V.acceptProb A O_N| := by
    have hY := hacc O_Y
    have hN := hacc O_N
    cases hOY : T.eval O_Y <;> cases hON : T.eval O_N
    · exact absurd (hOY.trans hON.symm) (Ne.symm hflip)
    · rw [hOY] at hY; rw [hON] at hN
      rw [hsum_compl O_Y] at hY
      change 1 - ε ≤ V.acceptProb A O_N at hN
      have : 1 - 2 * ε ≤ V.acceptProb A O_N - V.acceptProb A O_Y := by linarith
      exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [hOY] at hY; rw [hON] at hN
      rw [hsum_compl O_N] at hN
      change 1 - ε ≤ V.acceptProb A O_Y at hY
      have : 1 - 2 * ε ≤ V.acceptProb A O_Y - V.acceptProb A O_N := by linarith
      exact le_trans this (le_abs_self _)
    · exact absurd (hOY.trans hON.symm) (Ne.symm hflip)
  have hΛpos : 0 < T.treeSensitivity O_Y :=
    lt_of_lt_of_le zero_lt_one (T.one_le_treeSensitivity O_Y hSens)
  have h1 : 1 - 2 * ε ≤ (m : ℝ) / T.treeSensitivity O_Y := le_trans hgap hadv'
  exact (le_div_iff₀ hΛpos).mp h1

/-! ### 5. Concrete Asymmetric Separation Witness (`Λ = 5 / 2 < 4 = ρ_max²`) -/

/-- 2-bit AND Boolean function. -/
def and2 (z : Fin 2 → Bool) : Bool := z 0 && z 1

/-- 1-bit identity Boolean function. -/
def id1 (z : Fin 1 → Bool) : Bool := z 0

/-- Exact weighted FBS of `and2` at `(true, true)`: `w 0 + w 1`. -/
theorem weightedFbsPrimal_and2_allTrue {w : Fin 2 → ℝ} (hw : ∀ i, 0 ≤ w i) :
    weightedFbsPrimal and2 (fun _ => true) w = w 0 + w 1 := by
  classical
  have hle : weightedFbsPrimal and2 (fun _ => true) w ≤ w 0 + w 1 := by
    calc
      weightedFbsPrimal and2 (fun _ => true) w
        ≤ weightedFbsDual and2 (fun _ => true) w := weightedFbsPrimal_le_weightedFbsDual _ _ hw
      _ ≤ ∑ i : Fin 2, w i * (1 : ℝ) := weightedFbsDual_le_dual hw (dual_ones_feasible _ _)
      _ = w 0 + w 1 := by simp [Fin.sum_univ_two]
  have hge : w 0 + w 1 ≤ weightedFbsPrimal and2 (fun _ => true) w := by
    let B0 : Finset (Fin 2) := {0}
    let B1 : Finset (Fin 2) := {1}
    have h0 : B0 ∈ sensitiveBlocks and2 (fun _ => true) := by decide
    have h1 : B1 ∈ sensitiveBlocks and2 (fun _ => true) := by decide
    let α : Finset (Fin 2) → ℝ := fun B => if B = B0 then w 0 else if B = B1 then w 1 else 0
    have hα : WeightedPrimalFeasible and2 (fun _ => true) w α := by
      refine ⟨fun B _ => by simp only [α]; split_ifs <;> [exact hw 0; exact hw 1; exact le_rfl],
        fun i => ?_⟩
      fin_cases i
      · have hle0 : ∑ B ∈ (sensitiveBlocks and2 (fun _ => true)).filter (fun B => (0 : Fin 2) ∈ B), α B ≤
            ∑ B ∈ ({B0} : Finset (Finset (Fin 2))), α B := by
          rw [← Finset.sum_inter_add_sum_sdiff _ ({B0} : Finset (Finset (Fin 2)))]
          have hz : ∑ B ∈ ((sensitiveBlocks and2 (fun _ => true)).filter (fun B => (0 : Fin 2) ∈ B)) \ {B0}, α B = 0 := by
            refine Finset.sum_eq_zero fun B hB => ?_
            have hmem := Finset.mem_sdiff.mp hB
            have h0in : (0 : Fin 2) ∈ B := (Finset.mem_filter.mp hmem.1).2
            have hne0 : B ≠ B0 := by simpa using hmem.2
            simp only [α, hne0, ↓reduceIte]
            split_ifs with heq1
            · subst heq1; exfalso; revert h0in; decide
            · rfl
          rw [hz, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun B _ _ => by simp only [α]; split_ifs <;> [exact hw 0; exact hw 1; exact le_rfl]
        simpa [α] using hle0
      · have hle1 : ∑ B ∈ (sensitiveBlocks and2 (fun _ => true)).filter (fun B => (1 : Fin 2) ∈ B), α B ≤
            ∑ B ∈ ({B1} : Finset (Finset (Fin 2))), α B := by
          rw [← Finset.sum_inter_add_sum_sdiff _ ({B1} : Finset (Finset (Fin 2)))]
          have hz : ∑ B ∈ ((sensitiveBlocks and2 (fun _ => true)).filter (fun B => (1 : Fin 2) ∈ B)) \ {B1}, α B = 0 := by
            refine Finset.sum_eq_zero fun B hB => ?_
            have hmem := Finset.mem_sdiff.mp hB
            have h1in : (1 : Fin 2) ∈ B := (Finset.mem_filter.mp hmem.1).2
            have hne1 : B ≠ B1 := by simpa using hmem.2
            simp only [α, hne1, ↓reduceIte]
            split_ifs with heq0
            · subst heq0; exfalso; revert h1in; decide
            · rfl
          rw [hz, add_zero]
          exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
            fun B _ _ => by simp only [α]; split_ifs <;> [exact hw 0; exact hw 1; exact le_rfl]
        have hB10 : B1 ≠ B0 := by decide
        simpa [α, hB10] using hle1
    have hsub : ({B0, B1} : Finset (Finset (Fin 2))) ⊆ sensitiveBlocks and2 (fun _ => true) := by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl <;> assumption
    have hne01 : B0 ≠ B1 := by decide
    have hne10 : B1 ≠ B0 := by decide
    calc
      w 0 + w 1 = ∑ B ∈ ({B0, B1} : Finset (Finset (Fin 2))), α B := by
          rw [Finset.sum_pair hne01]; simp [α, hne10]
      _ ≤ ∑ B ∈ sensitiveBlocks and2 (fun _ => true), α B :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            fun B _ _ => by simp only [α]; split_ifs <;> [exact hw 0; exact hw 1; exact le_rfl]
      _ ≤ weightedFbsPrimal and2 (fun _ => true) w := weightedPrimal_le_weightedFbsPrimal hα
  linarith

/-- Exact FBS of `id1` at `(true)`: `1`. -/
theorem fbsPrimal_id1_true : fbsPrimal id1 (fun _ => true) = 1 := by
  apply le_antisymm
  · simpa using fbsPrimal_le_card id1 (fun _ => true)
  · refine one_le_fbsPrimal_of_nonempty ⟨{0}, ?_⟩
    decide

/-- Concrete depth-2 asymmetric visible tree on `Q = Fin 4`:
    - Root: `and2` (width 2, `fbs = 2`)
    - Child 0: `maj3` (width 3, `fbs = 3 / 2`) on leaves `0, 1, 2`
    - Child 1: `id1` (width 1, `fbs = 1`) on leaf `3`
    All leaves are at depth 2 and pairwise distinct. The uniform bound gives `ρ_max² = 2² = 4`,
    while our exact non-uniform sensitivity is `Λ(asymTree) = 3 / 2 + 1 = 5 / 2 < 4`. -/
def asymTree : NonUniformTree (Fin 4) :=
  .node 2 and2 fun i =>
    match i with
    | ⟨0, _⟩ => .node 3 maj3 fun j => .leaf ⟨j.val, by omega⟩
    | ⟨1, _⟩ => .node 1 id1 fun _ => .leaf ⟨3, by omega⟩

lemma asymTree_numLeaves : asymTree.numLeaves = 4 := by
  simp [asymTree, NonUniformTree.numLeaves, Fin.sum_univ_two]

lemma asymTree_leafQuery_injective : Function.Injective asymTree.leafQuery := by
  intro a b h
  revert a b h
  decide

lemma asymTree_allSensitive : asymTree.AllSensitive (fun _ : Fin 4 => true) := by
  refine ⟨⟨{0}, by decide⟩, fun i => ?_⟩
  fin_cases i
  · exact ⟨⟨{0, 1}, by decide⟩, fun _ => trivial⟩
  · exact ⟨⟨{0}, by decide⟩, fun _ => trivial⟩

/-- Exact sensitivity of `asymTree`: `Λ(asymTree) = 5 / 2`, strictly smaller than `ρ_max² = 4`. -/
theorem asymTree_sensitivity_eq :
    asymTree.treeSensitivity (fun _ : Fin 4 => true) = 5 / 2 := by
  have h0 : (NonUniformTree.node 3 maj3 fun j : Fin 3 => NonUniformTree.leaf (⟨j.val, by omega⟩ : Fin 4)).treeSensitivity
      (fun _ : Fin 4 => true) = 3 / 2 := by
    simp only [NonUniformTree.treeSensitivity, NonUniformTree.eval]
    exact fbsPrimal_maj3_allTrue
  have h1 : (NonUniformTree.node 1 id1 fun _ : Fin 1 => NonUniformTree.leaf (⟨3, by omega⟩ : Fin 4)).treeSensitivity
      (fun _ : Fin 4 => true) = 1 := by
    simp only [NonUniformTree.treeSensitivity, NonUniformTree.eval]
    exact fbsPrimal_id1_true
  simp only [asymTree, NonUniformTree.treeSensitivity]
  have heval : (fun i : Fin 2 =>
      (match i with
        | ⟨0, _⟩ => NonUniformTree.node 3 maj3 fun j => NonUniformTree.leaf (⟨j.val, by omega⟩ : Fin 4)
        | ⟨1, _⟩ => NonUniformTree.node 1 id1 fun _ => NonUniformTree.leaf (⟨3, by omega⟩ : Fin 4)).eval
        (fun _ : Fin 4 => true)) = fun _ => true := by
    ext i; fin_cases i <;> decide
  rw [heval, weightedFbsPrimal_and2_allTrue]
  · simp only [h0, h1]; norm_num
  · intro i; fin_cases i
    · dsimp only; rw [h0]; norm_num
    · dsimp only; rw [h1]; norm_num

/-- Strict separation: `Λ(asymTree) = 5 / 2 < 4 = (fbs and2)²`. -/
theorem asymTree_strict_separation :
    asymTree.treeSensitivity (fun _ : Fin 4 => true) <
      (fbsPrimal and2 (fun _ => true)) ^ 2 := by
  have hand2 : fbsPrimal and2 (fun _ => true) = 2 := by
    have h := weightedFbsPrimal_and2_allTrue (w := fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    rw [weightedFbsPrimal_const_one] at h
    linarith
  rw [asymTree_sensitivity_eq, hand2]
  norm_num

/-- Matching non-uniform interactive lower bound on `asymTree`:
    distinguishing advantage `≤ min 1 (m · 2 / 5)` (matching our adaptive-budget upper bound `2 / 5`,
    strictly tighter than the uniform `1 / 4` bound). -/
theorem witness_asymTree_interactive_lower_bound {Msg : Type*} {m : ℕ}
    (V : RandInteractiveChecker (Fin 4) Msg m) (A : ProverStrategy Msg) :
    ∃ O_N : Fin 4 → Bool,
      asymTree.eval O_N ≠ asymTree.eval (fun _ => true) ∧
      |V.acceptProb A (fun _ => true) - V.acceptProb A O_N| ≤ min 1 ((m : ℝ) * (2 / 5)) := by
  obtain ⟨O_N, hflip, hadv⟩ :=
    nonUniform_fbs_interactive_lower_bound asymTree asymTree_leafQuery_injective
      (fun _ => true) asymTree_allSensitive V A
  rw [asymTree_sensitivity_eq] at hadv
  have heq : (m : ℝ) / (5 / 2 : ℝ) = (m : ℝ) * (2 / 5) := by ring
  rw [heq] at hadv
  exact ⟨O_N, hflip, hadv⟩

end SensitiveDebate.FBSDebate
