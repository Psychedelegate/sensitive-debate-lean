import Mathlib

/-!
# Fractional Block Sensitivity (FBS) Debate — Definitions, Protocol, Completeness and Soundness

Formalizes Definitions 3.1–3.4, the recursive FBS debate protocol, Theorem 4.1 (Completeness),
and Theorem 4.2 (Soundness) from:

  Li, Xun, Chen, and Brown-Cohen,
  "How to Have a Sensitive Debate" (arXiv:2610.02557).

## What is proved (zero `sorry`, standard axioms only)
1. **Primal & Dual Fractional Block Sensitivity** (`fbsPrimal`, `fbsDual`, `fbs`):
   - Weak duality (`fbs_weak_duality_pointwise`, `fbsPrimal_le_fbsDual`).
   - Exact strong duality (`fbs_strong_duality`) and dual attainment (`exists_optimal_dual`),
     proved self-containedly from Mathlib's `geometric_hahn_banach_compact_closed`.
   - Sampling Lemma (`sampling_lemma`): when `(sensitiveBlocks f z).Nonempty` and
     `fbsPrimal f z ≤ ρ`, there is a probability distribution `p : Fin q → ℝ` hitting every
     sensitive block with probability at least `1 / ρ`.
2. **One-step Aggregator, Decomposition Tree & Recursive FBS Debate Protocol**:
   - `OneStepAggregator` (Def. 3.1) with explicit rejection (`Option.none`) and soundness on
     accepted decompositions.
   - `DecompositionTree` (Def. 3.2) indexed by depth `d`.
   - `Strategy` capturing arbitrary deterministic adaptive strategies of Alice (branching on
     Bob's sampled child at every level).
   - `bobDist` implementing Step 3 (`t_i / ∑_j t_j` from an optimal dual solution `t`, with a
     uniform fallback when `sensitiveBlocks f z = ∅` to avoid `0 / 0`).
   - `lossProb` giving the exact recursive probability in `[0, 1]` that Alice loses.
3. **Theorem 4.2 (Soundness, `fbs_debate_soundness`)**:
   If `1 ≤ ρ` and `a ≠ L x`, then for every depth `d` and every adaptive strategy `S`,
   `(ρ⁻¹) ^ d ≤ lossProb M L ρ x a S`.
   (Note: `1 ≤ ρ` is necessary for the theorem to hold when `d ≥ 1`, because if `0 < ρ < 1`
   then `ρ⁻¹ ^ d > 1` cannot lower-bound a probability in `[0, 1]`; in the paper's proof of (1),
   the immediate-loss branch `1 ≥ 1 / ρ` implicitly uses `1 ≤ ρ`.)
4. **Theorem 4.1 (Completeness, `fbs_debate_completeness`)**:
   Given a depth-`d` decomposition tree whose internal nodes all satisfy `fbsPrimal ≤ ρ`,
   the honest strategy wins with probability 1 (`lossProb = 0`).
5. **Non-vacuity witnesses**:
   Exact calculation `fbsPrimal maj3 (fun _ => true) = 3 / 2` for 3-bit majority, plus a
   concrete depth-2 instance instantiating both Theorem 4.2 (at `ρ = 3/2`, giving `4/9 ≤ lossProb`)
   and Theorem 4.1 (`lossProb = 0`).
-/

namespace SensitiveDebate.FBSDebate

open Finset

/-! ### 1. Boolean functions, sensitive blocks, primal and dual FBS (Defs. 3.3–3.4) -/

/-- Flip the coordinates in `B` of a Boolean vector `z : Fin q → Bool`. -/
def flipBlock {q : ℕ} (z : Fin q → Bool) (B : Finset (Fin q)) : Fin q → Bool :=
  fun i => if i ∈ B then !(z i) else z i

@[simp]
lemma flipBlock_empty {q : ℕ} (z : Fin q → Bool) : flipBlock z ∅ = z := by
  ext i; simp [flipBlock]

lemma flipBlock_diff {q : ℕ} (z g : Fin q → Bool) :
    flipBlock z (Finset.univ.filter (fun i => z i ≠ g i)) = g := by
  ext i
  simp only [flipBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases h : z i = g i
  · rw [ite_eq_right (not_not.mpr h)]; exact h
  · rw [ite_eq_left h]
    cases hz : z i <;> cases hg : g i <;> simp_all

/-- `B` is a sensitive block for `f` at `z` iff flipping `B` changes `f z`. -/
def IsSensitiveBlock {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (B : Finset (Fin q)) : Prop :=
  f (flipBlock z B) ≠ f z

/-- The finite family `S_z(f)` of all sensitive blocks for `f` at `z`. -/
def sensitiveBlocks {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    Finset (Finset (Fin q)) :=
  Finset.univ.filter (fun B => f (flipBlock z B) ≠ f z)

@[simp]
lemma mem_sensitiveBlocks {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {B : Finset (Fin q)} :
    B ∈ sensitiveBlocks f z ↔ f (flipBlock z B) ≠ f z := by
  simp [sensitiveBlocks]

lemma nonempty_of_mem_sensitiveBlocks {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {B : Finset (Fin q)} (hB : B ∈ sensitiveBlocks f z) : B.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty]
  intro hE
  subst hE
  rw [mem_sensitiveBlocks, flipBlock_empty] at hB
  exact hB rfl

/-- Primal feasibility for `fbs_z(f)` (Def. 3.3). -/
def PrimalFeasible {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (w : Finset (Fin q) → ℝ) : Prop :=
  (∀ B ∈ sensitiveBlocks f z, 0 ≤ w B) ∧
  (∀ i : Fin q, ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), w B ≤ 1)

/-- Dual feasibility for `fbs_z(f)` (Def. 3.4). -/
def DualFeasible {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (t : Fin q → ℝ) : Prop :=
  (∀ i : Fin q, 0 ≤ t i) ∧
  (∀ B ∈ sensitiveBlocks f z, 1 ≤ ∑ i ∈ B, t i)

/-- Primal fractional block sensitivity `fbs_z(f)` (Def. 3.3). -/
noncomputable def fbsPrimal {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) : ℝ :=
  sSup { v : ℝ | ∃ w, PrimalFeasible f z w ∧ v = ∑ B ∈ sensitiveBlocks f z, w B }

/-- Dual fractional block sensitivity `fbs_z(f)` (Def. 3.4). -/
noncomputable def fbsDual {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) : ℝ :=
  sInf { v : ℝ | ∃ t, DualFeasible f z t ∧ v = ∑ i : Fin q, t i }

/-- Global fractional block sensitivity `fbs(f) = max_z fbs_z(f)` (Def. 3.3). -/
noncomputable def fbs {q : ℕ} (f : (Fin q → Bool) → Bool) : ℝ :=
  sSup { v : ℝ | ∃ z : Fin q → Bool, v = fbsPrimal f z }

/-- A probability distribution on `Fin q`. -/
def IsProbDist {q : ℕ} (p : Fin q → ℝ) : Prop :=
  (∀ i : Fin q, 0 ≤ p i) ∧ ∑ i : Fin q, p i = 1

/-! ### 2. Weak duality and basic bounds -/

lemma sum_filter_mem_comm {q : ℕ} (S : Finset (Finset (Fin q)))
    (g : Finset (Fin q) → Fin q → ℝ) :
    ∑ B ∈ S, ∑ i ∈ B, g B i = ∑ i : Fin q, ∑ B ∈ S.filter (fun B => i ∈ B), g B i := by
  calc
    ∑ B ∈ S, ∑ i ∈ B, g B i
      = ∑ B ∈ S, ∑ i : Fin q, if i ∈ B then g B i else 0 := by
          refine Finset.sum_congr rfl fun B _ => ?_
          rw [← Finset.sum_filter]
          congr 1
          ext i
          simp
    _ = ∑ i : Fin q, ∑ B ∈ S, if i ∈ B then g B i else 0 := Finset.sum_comm
    _ = ∑ i : Fin q, ∑ B ∈ S.filter (fun B => i ∈ B), g B i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_filter]

/-- Pointwise weak duality: every primal value is at most every dual value. -/
theorem fbs_weak_duality_pointwise {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Finset (Fin q) → ℝ} {t : Fin q → ℝ}
    (hw : PrimalFeasible f z w) (ht : DualFeasible f z t) :
    ∑ B ∈ sensitiveBlocks f z, w B ≤ ∑ i : Fin q, t i := by
  calc
    ∑ B ∈ sensitiveBlocks f z, w B
      ≤ ∑ B ∈ sensitiveBlocks f z, w B * ∑ i ∈ B, t i := by
          refine Finset.sum_le_sum fun B hB => ?_
          have h1 : 1 ≤ ∑ i ∈ B, t i := ht.2 B hB
          nlinarith [hw.1 B hB]
    _ = ∑ B ∈ sensitiveBlocks f z, ∑ i ∈ B, w B * t i := by
          refine Finset.sum_congr rfl fun B _ => Finset.mul_sum _ _ _
    _ = ∑ i : Fin q, ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), w B * t i :=
          sum_filter_mem_comm _ _
    _ = ∑ i : Fin q, (∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), w B) * t i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ i : Fin q, 1 * t i := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hw.2 i) (ht.1 i)
    _ = ∑ i : Fin q, t i := by simp

lemma primal_zero_feasible {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    PrimalFeasible f z (fun _ => 0) := by
  refine ⟨fun _ _ => le_rfl, fun i => ?_⟩
  simp

lemma dual_ones_feasible {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    DualFeasible f z (fun _ => 1) := by
  refine ⟨fun _ => zero_le_one, fun B hB => ?_⟩
  have hne := nonempty_of_mem_sensitiveBlocks hB
  have hcard : 1 ≤ B.card := Finset.one_le_card.mpr hne
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hcard

lemma fbsPrimal_set_nonempty {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    { v : ℝ | ∃ w, PrimalFeasible f z w ∧ v = ∑ B ∈ sensitiveBlocks f z, w B }.Nonempty :=
  ⟨0, fun _ => 0, primal_zero_feasible f z, by simp⟩

lemma fbsPrimal_set_bddAbove {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    BddAbove { v : ℝ | ∃ w, PrimalFeasible f z w ∧ v = ∑ B ∈ sensitiveBlocks f z, w B } := by
  refine ⟨(q : ℝ), ?_⟩
  rintro v ⟨w, hw, rfl⟩
  have h := fbs_weak_duality_pointwise hw (dual_ones_feasible f z)
  simpa using h

lemma fbsDual_set_nonempty {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    { v : ℝ | ∃ t, DualFeasible f z t ∧ v = ∑ i : Fin q, t i }.Nonempty :=
  ⟨(q : ℝ), fun _ => 1, dual_ones_feasible f z, by simp⟩

lemma fbsDual_set_bddBelow {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    BddBelow { v : ℝ | ∃ t, DualFeasible f z t ∧ v = ∑ i : Fin q, t i } := by
  refine ⟨0, ?_⟩
  rintro v ⟨t, ht, rfl⟩
  exact Finset.sum_nonneg fun i _ => ht.1 i

lemma primal_le_fbsPrimal {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {w : Finset (Fin q) → ℝ} (hw : PrimalFeasible f z w) :
    ∑ B ∈ sensitiveBlocks f z, w B ≤ fbsPrimal f z :=
  le_csSup (fbsPrimal_set_bddAbove f z) ⟨w, hw, rfl⟩

lemma fbsDual_le_dual {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {t : Fin q → ℝ} (ht : DualFeasible f z t) :
    fbsDual f z ≤ ∑ i : Fin q, t i :=
  csInf_le (fbsDual_set_bddBelow f z) ⟨t, ht, rfl⟩

/-- Weak duality: `fbsPrimal f z ≤ fbsDual f z`. -/
theorem fbsPrimal_le_fbsDual {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    fbsPrimal f z ≤ fbsDual f z := by
  refine csSup_le (fbsPrimal_set_nonempty f z) ?_
  rintro v ⟨w, hw, rfl⟩
  refine le_csInf (fbsDual_set_nonempty f z) ?_
  rintro u ⟨t, ht, rfl⟩
  exact fbs_weak_duality_pointwise hw ht

lemma fbsPrimal_nonneg {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    0 ≤ fbsPrimal f z := by
  have h := primal_le_fbsPrimal (primal_zero_feasible f z)
  simpa using h

lemma fbsPrimal_le_card {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    fbsPrimal f z ≤ (q : ℝ) := by
  refine csSup_le (fbsPrimal_set_nonempty f z) ?_
  rintro v ⟨w, hw, rfl⟩
  have h := fbs_weak_duality_pointwise hw (dual_ones_feasible f z)
  simpa using h

lemma fbsPrimal_eq_zero_of_empty {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    (hE : sensitiveBlocks f z = ∅) :
    fbsPrimal f z = 0 := by
  apply le_antisymm _ (fbsPrimal_nonneg f z)
  refine csSup_le (fbsPrimal_set_nonempty f z) ?_
  rintro v ⟨w, _, rfl⟩
  simp [hE]

lemma one_le_fbsPrimal_of_nonempty {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    (hS : (sensitiveBlocks f z).Nonempty) :
    1 ≤ fbsPrimal f z := by
  classical
  have ⟨B0, hB0⟩ := hS
  let w : Finset (Fin q) → ℝ := fun B => if B = B0 then 1 else 0
  have hw : PrimalFeasible f z w := by
    refine ⟨fun B _ => by simp only [w]; split_ifs <;> norm_num, fun i => ?_⟩
    calc
      ∑ B ∈ (sensitiveBlocks f z).filter (fun B => i ∈ B), w B
        ≤ ∑ B ∈ sensitiveBlocks f z, w B := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro B _ _
            simp only [w]; split_ifs <;> norm_num
      _ = 1 := by simp [w, hB0]
  have hle := primal_le_fbsPrimal hw
  have hsum : ∑ B ∈ sensitiveBlocks f z, w B = 1 := by simp [w, hB0]
  linarith

/-! ### 3. Strong duality & Sampling Lemma via Hahn-Banach separation -/

private lemma continuousOn_finset_inf' {E ι : Type*} [TopologicalSpace E] [DecidableEq ι]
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

private lemma continuous_finset_sum_apply {q : ℕ} (s : Finset (Fin q)) :
    Continuous (fun p : Fin q → ℝ => ∑ i ∈ s, p i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t ha ih =>
    simp_rw [Finset.sum_cons]
    exact (continuous_apply a).add ih

private lemma strongDual_fin_apply {α : Type*} [Fintype α] [DecidableEq α]
    (L : StrongDual ℝ (α → ℝ)) (y : α → ℝ) :
    L y = ∑ j : α, y j * L (Pi.single j 1) := by
  have hy : y = ∑ j : α, y j • Pi.single j (1 : ℝ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hy]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]

/-- Exact sampling distribution attaining `(fbsPrimal f z)⁻¹` on every sensitive block,
    proved directly via `geometric_hahn_banach_compact_closed`. -/
theorem exists_sampling_dist_exact {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool)
    (hS : (sensitiveBlocks f z).Nonempty) :
    ∃ p : Fin q → ℝ, IsProbDist p ∧
      ∀ B ∈ sensitiveBlocks f z, (fbsPrimal f z)⁻¹ ≤ ∑ i ∈ B, p i := by
  classical
  set S : Finset (Finset (Fin q)) := sensitiveBlocks f z
  set V : ℝ := fbsPrimal f z
  have hV1 : 1 ≤ V := one_le_fbsPrimal_of_nonempty hS
  have hVpos : 0 < V := by linarith
  -- Obtain a coordinate i0 : Fin q from a sensitive block
  have ⟨B0, hB0⟩ := hS
  obtain ⟨i0, _⟩ := nonempty_of_mem_sensitiveBlocks hB0
  let Δ : Set (Fin q → ℝ) := { p | IsProbDist p }
  have hΔne : Δ.Nonempty := by
    refine ⟨Pi.single i0 1, fun i => ?_, ?_⟩
    · by_cases hi : i = i0
      · subst hi; simp
      · simp [Pi.single_eq_of_ne hi]
    · simp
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
      have hsumCont : Continuous (fun p : Fin q → ℝ => ∑ i : Fin q, p i) :=
        continuous_finset_sum_apply Finset.univ
      have h2 : IsClosed { p : Fin q → ℝ | ∑ i : Fin q, p i = 1 } :=
        isClosed_eq hsumCont continuous_const
      exact h1.inter h2
    · intro p hp i _
      refine ⟨hp.1 i, ?_⟩
      have hle : p i ≤ ∑ j : Fin q, p j :=
        Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
      linarith [hp.2]
  -- Maximize g(p) = min_{B ∈ S} ∑_{i ∈ B} p i over the compact simplex Δ
  let g : (Fin q → ℝ) → ℝ := fun p => S.inf' hS (fun B => ∑ i ∈ B, p i)
  have hgCont : ContinuousOn g Δ :=
    continuousOn_finset_inf' S hS Δ (fun B p => ∑ i ∈ B, p i) fun B _ =>
      (continuous_finset_sum_apply B).continuousOn
  obtain ⟨pStar, hpStarΔ, hpStarMax⟩ := hΔcomp.exists_isMaxOn hΔne hgCont
  refine ⟨pStar, hpStarΔ, ?_⟩
  suffices hmin : V⁻¹ ≤ g pStar by
    intro B hB
    exact le_trans hmin (Finset.inf'_le (f := fun B => ∑ i ∈ B, pStar i) hB)
  by_contra hlt
  push Not at hlt
  have hgStarNonneg : 0 ≤ g pStar :=
    Finset.le_inf' hS _ fun B _ => Finset.sum_nonneg fun i _ => hpStarΔ.1 i
  set γ : ℝ := (g pStar + V⁻¹) / 2
  have hγ_gt : g pStar < γ := by dsimp [γ]; linarith
  have hγ_lt : γ < V⁻¹ := by dsimp [γ]; linarith
  have hγ_pos : 0 < γ := by linarith
  -- Separate s = T '' Δ from u = { y | ∀ B, γ ≤ y B } in (Sub → ℝ)
  let Sub := { B : Finset (Fin q) // B ∈ S }
  let T : (Fin q → ℝ) → (Sub → ℝ) := fun p B => ∑ i ∈ B.1, p i
  let s : Set (Sub → ℝ) := T '' Δ
  let u : Set (Sub → ℝ) := { y | ∀ B : Sub, γ ≤ y B }
  have hTcont : ContinuousOn T Δ :=
    continuousOn_pi.mpr fun B =>
      (continuous_finset_sum_apply B.1).continuousOn
  have hsComp : IsCompact s := hΔcomp.image_of_continuousOn hTcont
  have hsConv : Convex ℝ s := by
    rintro _ ⟨p1, hp1, rfl⟩ _ ⟨p2, hp2, rfl⟩ a b ha hb hab
    refine ⟨a • p1 + b • p2, hΔconv hp1 hp2 ha hb hab, ?_⟩
    ext B
    simp only [T, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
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
    rw [strongDual_fin_apply]; simp [c, Finset.mul_sum]
  have hsum_pos : 0 < ∑ B : Sub, c B := by
    have hge : 0 ≤ ∑ B : Sub, c B := Finset.sum_nonneg fun B _ => hc_nonneg B
    rcases lt_or_eq_of_le hge with hpos | hzero
    · exact hpos
    · exfalso
      have hall : ∀ B : Sub, c B = 0 := fun B =>
        (Finset.sum_eq_zero_iff_of_nonneg fun B' _ => hc_nonneg B').mp hzero.symm B (Finset.mem_univ B)
      have h1 : L (T pStar) = 0 := by rw [strongDual_fin_apply]; simp [c, hall]
      have h2 : L (fun _ : Sub => γ) = 0 := by rw [hLy0, ← hzero, mul_zero]
      have h3 := hLa (T pStar) ⟨pStar, hpStarΔ, rfl⟩
      have h4 := hLb (fun _ : Sub => γ) hy0_mem
      linarith
  set M : ℝ := γ * ∑ B : Sub, c B
  have hMpos : 0 < M := mul_pos hγ_pos hsum_pos
  -- Build a primal-feasible weight w with objective 1 / γ > V
  let w : Finset (Fin q) → ℝ := fun B => if hB : B ∈ S then c ⟨B, hB⟩ / M else 0
  have hw : PrimalFeasible f z w := by
    refine ⟨fun B hB => ?_, fun i => ?_⟩
    · have hBS : B ∈ S := hB
      simp only [w, hBS, ↓reduceDIte]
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
          ∑ B ∈ S.filter (fun B => i ∈ B), if hB : B ∈ S then c ⟨B, hB⟩ else 0 := by
        rw [strongDual_fin_apply]
        have hTsingle : ∀ B : Sub, T (Pi.single i 1) B = if i ∈ B.1 then 1 else 0 := by
          intro B
          simp only [T, Pi.single_apply, Finset.sum_ite_eq']
        simp_rw [hTsingle]
        trans (∑ B : Sub, if i ∈ B.1 then c B else 0)
        · refine Finset.sum_congr rfl fun B _ => ?_
          split_ifs <;> simp [c]
        · rw [Finset.sum_filter]
          rw [← Finset.sum_attach (s := S) (f := fun B => if i ∈ B then (if hB : B ∈ S then c ⟨B, hB⟩ else 0) else 0)]
          refine Finset.sum_congr rfl fun B _ => ?_
          simp [B.2]
      have hsum_i : ∑ B ∈ S.filter (fun B => i ∈ B), w B = L (T (Pi.single i 1)) / M := by
        rw [hLi_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun B hB => ?_
        have hBS : B ∈ S := (Finset.mem_filter.mp hB).1
        simp [w, hBS]
      rw [hsum_i, div_le_one hMpos]
      exact le_of_lt hLi
  have hsum_w : ∑ B ∈ S, w B = γ⁻¹ := by
    have hattach : ∑ B ∈ S, w B = ∑ B : Sub, c B / M := by
      rw [← Finset.sum_attach (s := S) (f := w)]
      refine Finset.sum_congr rfl fun B _ => ?_
      simp [w, B.2]
    rw [hattach, ← Finset.sum_div]
    dsimp [M]
    have hne : ∑ B : Sub, c B ≠ 0 := ne_of_gt hsum_pos
    have hγne : γ ≠ 0 := ne_of_gt hγ_pos
    field_simp
  have hleV : γ⁻¹ ≤ V := by
    rw [← hsum_w]
    exact primal_le_fbsPrimal hw
  have hVlt : V < γ⁻¹ := by
    rw [lt_inv_comm₀ hVpos hγ_pos]
    exact hγ_lt
  linarith

/-- Attainment of an optimal dual solution with total weight `fbsPrimal f z`. -/
theorem exists_optimal_dual {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    ∃ t : Fin q → ℝ, DualFeasible f z t ∧ ∑ i : Fin q, t i = fbsPrimal f z := by
  by_cases hS : (sensitiveBlocks f z).Nonempty
  · obtain ⟨p, hp, hhit⟩ := exists_sampling_dist_exact f z hS
    have hVpos : 0 < fbsPrimal f z := lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
    refine ⟨fun i => fbsPrimal f z * p i, ?_, ?_⟩
    · refine ⟨fun i => mul_nonneg (le_of_lt hVpos) (hp.1 i), fun B hB => ?_⟩
      rw [← Finset.mul_sum]
      calc
        (1 : ℝ) = fbsPrimal f z * (fbsPrimal f z)⁻¹ := (mul_inv_cancel₀ (ne_of_gt hVpos)).symm
        _ ≤ fbsPrimal f z * ∑ i ∈ B, p i := mul_le_mul_of_nonneg_left (hhit B hB) (le_of_lt hVpos)
    · rw [← Finset.mul_sum, hp.2, mul_one]
  · have hE : sensitiveBlocks f z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
    refine ⟨fun _ => 0, ⟨fun _ => le_rfl, fun B hB => by simp [hE] at hB⟩, ?_⟩
    simp [fbsPrimal_eq_zero_of_empty hE]

/-- Exact LP strong duality: `fbsPrimal f z = fbsDual f z`. -/
theorem fbs_strong_duality {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    fbsPrimal f z = fbsDual f z := by
  apply le_antisymm (fbsPrimal_le_fbsDual f z)
  obtain ⟨t, ht, hsum⟩ := exists_optimal_dual f z
  calc
    fbsDual f z ≤ ∑ i : Fin q, t i := fbsDual_le_dual ht
    _ = fbsPrimal f z := hsum

/-- Sampling Lemma: when `(sensitiveBlocks f z).Nonempty` and `fbsPrimal f z ≤ ρ`,
    there exists a probability distribution on `Fin q` hitting every sensitive block with
    probability at least `1 / ρ`. -/
theorem sampling_lemma {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool} {ρ : ℝ}
    (hS : (sensitiveBlocks f z).Nonempty) (hρ : fbsPrimal f z ≤ ρ) :
    ∃ p : Fin q → ℝ, IsProbDist p ∧
      ∀ B ∈ sensitiveBlocks f z, 1 / ρ ≤ ∑ i ∈ B, p i := by
  obtain ⟨p, hp, hhit⟩ := exists_sampling_dist_exact f z hS
  have hVpos : 0 < fbsPrimal f z := lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
  refine ⟨p, hp, fun B hB => ?_⟩
  rw [one_div]
  exact le_trans (inv_anti₀ hVpos hρ) (hhit B hB)

/-! ### 4. One-step aggregators and decomposition trees (Defs. 3.1–3.2) -/

/-- A width-`q` one-step aggregator `M_D` for language `L : X → Bool` (Def. 3.1).
    `agg x y = none` represents rejection (`⊥`); `agg x y = some f` represents an accepted
    one-step decomposition with Boolean aggregation function `f : (Fin q → Bool) → Bool`
    satisfying `f (L ∘ y) = L x`. -/
structure OneStepAggregator (X : Type*) (q : ℕ) (L : X → Bool) where
  agg : X → (Fin q → X) → Option ((Fin q → Bool) → Bool)
  sound : ∀ (x : X) (y : Fin q → X) (f : (Fin q → Bool) → Bool),
    agg x y = some f → f (fun i => L (y i)) = L x

/-- A depth-`d`, width-`q` decomposition tree for `x` with leaf oracle `O : Q → Bool` (Def. 3.2). -/
inductive DecompositionTree {X Q : Type*} {q : ℕ} (L : X → Bool)
    (M : OneStepAggregator X q L) (O : Q → Bool) : ℕ → X → Type _
  | leaf (x : X) (query : Q) (hO : L x = O query) :
      DecompositionTree L M O 0 x
  | node {d : ℕ} (x : X) (children : Fin q → X) (f : (Fin q → Bool) → Bool)
      (hacc : M.agg x children = some f)
      (subtrees : ∀ i : Fin q, DecompositionTree L M O d (children i)) :
      DecompositionTree L M O (d + 1) x

/-- Every internal node in the decomposition tree satisfies the FBS bound `≤ ρ` on true child answers. -/
def DecompositionTree.FBSBounded {X Q : Type*} {q : ℕ} {L : X → Bool}
    {M : OneStepAggregator X q L} {O : Q → Bool} (ρ : ℝ) :
    ∀ {d : ℕ} {x : X}, DecompositionTree L M O d x → Prop
  | 0, _, .leaf _ _ _ => True
  | _ + 1, _, .node _ children f _ subtrees =>
      fbsPrimal f (fun i => L (children i)) ≤ ρ ∧
      ∀ i : Fin q, (subtrees i).FBSBounded ρ

/-! ### 5. Recursive FBS Debate Protocol, Theorem 4.2 (Soundness) & Theorem 4.1 (Completeness) -/

/-- Bob's canonical sampling distribution from Step 3 of the FBS Debate Protocol:
    `p_i = t_i / ∑_j t_j` where `t` is an optimal dual solution, with a uniform fallback when
    `sensitiveBlocks f z = ∅` (where the optimal dual is `t = 0`). -/
noncomputable def bobDist {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) : Fin q → ℝ :=
  if _hS : (sensitiveBlocks f z).Nonempty then
    let t := Classical.choose (exists_optimal_dual f z)
    fun i => t i / ∑ j : Fin q, t j
  else
    fun _ => if (0 < q) then (q : ℝ)⁻¹ else 0

lemma bobDist_nonneg {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) (i : Fin q) :
    0 ≤ bobDist f z i := by
  unfold bobDist
  split_ifs with hS hq
  · have ht := Classical.choose_spec (exists_optimal_dual f z)
    have hsum_pos : 0 < ∑ j : Fin q, Classical.choose (exists_optimal_dual f z) j := by
      rw [ht.2]
      exact lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
    exact div_nonneg (ht.1.1 i) (le_of_lt hsum_pos)
  · positivity
  · exact le_rfl

lemma bobDist_sum_le_one {q : ℕ} (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    ∑ i : Fin q, bobDist f z i ≤ 1 := by
  unfold bobDist
  split_ifs with hS hq
  · have ht := Classical.choose_spec (exists_optimal_dual f z)
    have hsum_pos : 0 < ∑ j : Fin q, Classical.choose (exists_optimal_dual f z) j := by
      rw [ht.2]
      exact lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
    rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    rw [mul_inv_cancel₀ hqne]
  · simp

lemma bobDist_sum_eq_one {q : ℕ} (hq : 0 < q) (f : (Fin q → Bool) → Bool) (z : Fin q → Bool) :
    ∑ i : Fin q, bobDist f z i = 1 := by
  unfold bobDist
  split_ifs with hS
  · have ht := Classical.choose_spec (exists_optimal_dual f z)
    have hsum_pos : 0 < ∑ j : Fin q, Classical.choose (exists_optimal_dual f z) j := by
      rw [ht.2]
      exact lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
    rw [← Finset.sum_div, div_self (ne_of_gt hsum_pos)]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hq)
    rw [mul_inv_cancel₀ hqne]

/-- Key one-step bound used in the proof of Theorem 4.2: if `B` is sensitive and
    `fbsPrimal f z ≤ ρ`, Bob's distribution hits `B` with probability at least `ρ⁻¹`. -/
lemma bobDist_hits_sensitive {q : ℕ} {f : (Fin q → Bool) → Bool} {z : Fin q → Bool}
    {B : Finset (Fin q)} {ρ : ℝ}
    (hB : B ∈ sensitiveBlocks f z) (hρ : fbsPrimal f z ≤ ρ) :
    ρ⁻¹ ≤ ∑ i ∈ B, bobDist f z i := by
  have hS : (sensitiveBlocks f z).Nonempty := ⟨B, hB⟩
  unfold bobDist
  simp only [hS, ↓reduceDIte]
  have ht := Classical.choose_spec (exists_optimal_dual f z)
  set t := Classical.choose (exists_optimal_dual f z)
  have hVpos : 0 < fbsPrimal f z := lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
  have hsum_eq : ∑ j : Fin q, t j = fbsPrimal f z := ht.2
  rw [← Finset.sum_div, hsum_eq]
  calc
    ρ⁻¹ ≤ (fbsPrimal f z)⁻¹ := inv_anti₀ hVpos hρ
    _ = 1 / fbsPrimal f z := (one_div _).symm
    _ ≤ (∑ i ∈ B, t i) / fbsPrimal f z :=
        div_le_div_of_nonneg_right (ht.1.2 B hB) (le_of_lt hVpos)

/-- An arbitrary deterministic adaptive strategy for Alice in a depth-`d`, width-`q`
    FBS debate: at each non-leaf level, Alice chooses sub-problems `y`, claimed answers `z`,
    and a continuation strategy `next i` for each child `i : Fin q` Bob may sample. -/
inductive Strategy (X : Type*) (q : ℕ) : ℕ → Type _
  | leaf : Strategy X q 0
  | node {d : ℕ} (y : Fin q → X) (z : Fin q → Bool) (next : Fin q → Strategy X q d) :
      Strategy X q (d + 1)

/-- Exact probability that Alice loses the depth-`d` FBS debate starting from problem `x`
    and claimed answer `a` under strategy `S`. -/
noncomputable def lossProb {X : Type*} {q : ℕ} {L : X → Bool}
    (M : OneStepAggregator X q L) (ρ : ℝ) :
    ∀ {d : ℕ}, X → Bool → Strategy X q d → ℝ
  | 0, x, a, .leaf => if a ≠ L x then 1 else 0
  | _ + 1, x, a, .node y z next =>
      match M.agg x y with
      | none => 1
      | some f =>
          if f z ≠ a then 1
          else if ¬ (fbsPrimal f z ≤ ρ) then 1
          else ∑ i : Fin q, bobDist f z i * lossProb M ρ (y i) (z i) (next i)

lemma lossProb_nonneg {X : Type*} {q : ℕ} {L : X → Bool}
    (M : OneStepAggregator X q L) (ρ : ℝ) :
    ∀ {d : ℕ} (x : X) (a : Bool) (S : Strategy X q d), 0 ≤ lossProb M ρ x a S
  | 0, x, a, .leaf => by
      simp only [lossProb]; split_ifs <;> norm_num
  | _ + 1, x, a, .node y z next => by
      simp only [lossProb]
      cases h : M.agg x y with
      | none => norm_num
      | some f =>
          dsimp only
          split_ifs
          · norm_num
          · exact Finset.sum_nonneg fun i _ =>
              mul_nonneg (bobDist_nonneg f z i) (lossProb_nonneg M ρ (y i) (z i) (next i))
          · norm_num

lemma lossProb_le_one {X : Type*} {q : ℕ} {L : X → Bool}
    (M : OneStepAggregator X q L) (ρ : ℝ) :
    ∀ {d : ℕ} (x : X) (a : Bool) (S : Strategy X q d), lossProb M ρ x a S ≤ 1
  | 0, x, a, .leaf => by
      simp only [lossProb]; split_ifs <;> norm_num
  | _ + 1, x, a, .node y z next => by
      simp only [lossProb]
      cases h : M.agg x y with
      | none => norm_num
      | some f =>
          dsimp only
          split_ifs
          · norm_num
          · calc
              ∑ i : Fin q, bobDist f z i * lossProb M ρ (y i) (z i) (next i)
                ≤ ∑ i : Fin q, bobDist f z i * 1 := by
                    refine Finset.sum_le_sum fun i _ =>
                      mul_le_mul_of_nonneg_left (lossProb_le_one M ρ (y i) (z i) (next i))
                        (bobDist_nonneg f z i)
              _ = ∑ i : Fin q, bobDist f z i := by simp
              _ ≤ 1 := bobDist_sum_le_one f z
          · norm_num

/-- **Theorem 4.2 (Soundness of FBS Debate)** from arXiv:2610.02557.
    If `1 ≤ ρ` and Alice's top-level claim `a` disagrees with `L x`, then for every
    depth `d` and every adaptive strategy `S`, Alice loses with probability at least `ρ⁻ᵈ`. -/
theorem fbs_debate_soundness {X : Type*} {q : ℕ} {L : X → Bool}
    (M : OneStepAggregator X q L) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∀ {d : ℕ} (x : X) (a : Bool) (S : Strategy X q d),
      a ≠ L x → (ρ⁻¹) ^ d ≤ lossProb M ρ x a S
  | 0, x, a, .leaf, hne => by
      simp [lossProb, hne]
  | d + 1, x, a, .node y z next, hne => by
      have hinv_le_one : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
      have hinv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
      have hpow_le_one : (ρ⁻¹) ^ (d + 1) ≤ 1 := pow_le_one₀ hinv_nonneg hinv_le_one
      simp only [lossProb]
      cases hacc : M.agg x y with
      | none => exact hpow_le_one
      | some f =>
          dsimp only
          by_cases hcons : f z ≠ a
          · rw [ite_eq_left hcons]; exact hpow_le_one
          · rw [ite_eq_right hcons]
            push Not at hcons
            by_cases hstab : ¬ (fbsPrimal f z ≤ ρ)
            · rw [ite_eq_left hstab]; exact hpow_le_one
            · rw [ite_eq_right hstab]
              push Not at hstab
              let g : Fin q → Bool := fun i => L (y i)
              let B : Finset (Fin q) := Finset.univ.filter (fun i => z i ≠ g i)
              have hBsens : B ∈ sensitiveBlocks f z := by
                rw [mem_sensitiveBlocks, flipBlock_diff]
                have hfg : f g = L x := M.sound x y f hacc
                rw [hfg, hcons]
                exact hne.symm
              have hhit : ρ⁻¹ ≤ ∑ i ∈ B, bobDist f z i :=
                bobDist_hits_sensitive hBsens hstab
              calc
                (ρ⁻¹) ^ (d + 1)
                  = ρ⁻¹ * (ρ⁻¹) ^ d := by rw [pow_succ']
                _ ≤ (∑ i ∈ B, bobDist f z i) * (ρ⁻¹) ^ d :=
                    mul_le_mul_of_nonneg_right hhit (pow_nonneg hinv_nonneg d)
                _ = ∑ i ∈ B, bobDist f z i * (ρ⁻¹) ^ d := Finset.sum_mul _ _ _
                _ ≤ ∑ i ∈ B, bobDist f z i * lossProb M ρ (y i) (z i) (next i) := by
                    refine Finset.sum_le_sum fun i hi => ?_
                    have hzi : z i ≠ L (y i) := (Finset.mem_filter.mp hi).2
                    exact mul_le_mul_of_nonneg_left
                      (fbs_debate_soundness M hρ (y i) (z i) (next i) hzi)
                      (bobDist_nonneg f z i)
                _ ≤ ∑ i : Fin q, bobDist f z i * lossProb M ρ (y i) (z i) (next i) := by
                    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B) ?_
                    intro i _ _
                    exact mul_nonneg (bobDist_nonneg f z i)
                      (lossProb_nonneg M ρ (y i) (z i) (next i))

/-- Honest strategy derived from a decomposition tree (always answers truthfully). -/
def honestStrategy {X Q : Type*} {q : ℕ} {L : X → Bool}
    {M : OneStepAggregator X q L} {O : Q → Bool} :
    ∀ {d : ℕ} {x : X}, DecompositionTree L M O d x → Strategy X q d
  | 0, _, .leaf _ _ _ => .leaf
  | _ + 1, _, .node _ children _ _ subtrees =>
      .node children (fun i => L (children i)) (fun i => honestStrategy (subtrees i))

/-- **Theorem 4.1 (Completeness of FBS Debate)** from arXiv:2610.02557.
    If there is a depth-`d` decomposition tree for `x` whose internal nodes satisfy
    `fbsPrimal ≤ ρ`, then the honest strategy never loses (`lossProb = 0`). -/
theorem fbs_debate_completeness {X Q : Type*} {q : ℕ} {L : X → Bool}
    {M : OneStepAggregator X q L} {O : Q → Bool} {ρ : ℝ} :
    ∀ {d : ℕ} {x : X} (T : DecompositionTree L M O d x),
      T.FBSBounded ρ → lossProb M ρ x (L x) (honestStrategy T) = 0
  | 0, x, .leaf _ _ _, _ => by
      simp [honestStrategy, lossProb]
  | _ + 1, x, .node _ children f hacc subtrees, hB => by
      obtain ⟨hfbs, hsub⟩ := hB
      simp only [honestStrategy, lossProb]
      rw [hacc]
      have hcons : f (fun i => L (children i)) = L x := M.sound x children f hacc
      simp only [hcons, ne_eq, not_true_eq_false, ↓reduceIte, hfbs]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [fbs_debate_completeness (subtrees i) (hsub i), mul_zero]

/-! ### 6. Concrete non-vacuity witness (3-bit majority, depth 2, `ρ = 3 / 2`) -/

/-- 3-bit majority Boolean function. -/
def maj3 (z : Fin 3 → Bool) : Bool :=
  (z 0 && z 1) || (z 0 && z 2) || (z 1 && z 2)

/-- Exact calculation: `fbsPrimal maj3 (true, true, true) = 3 / 2`. -/
theorem fbsPrimal_maj3_allTrue : fbsPrimal maj3 (fun _ => true) = 3 / 2 := by
  classical
  have hle : fbsPrimal maj3 (fun _ => true) ≤ 3 / 2 := by
    let t : Fin 3 → ℝ := fun _ => 1 / 2
    have ht : DualFeasible maj3 (fun _ => true) t := by
      refine ⟨fun _ => by norm_num, fun B hB => ?_⟩
      have hcard : 2 ≤ B.card := by
        by_contra hlt
        push Not at hlt
        have hlt2 : B.card ≤ 1 := Nat.lt_succ_iff.mp hlt
        rw [mem_sensitiveBlocks] at hB
        -- Any subset of Fin 3 with card ≤ 1 leaves at least 2 true bits, so maj3 = true
        have h012 : maj3 (flipBlock (fun _ => true) B) = true := by
          fin_cases B <;> simp_all [maj3, flipBlock]
        exact hB h012
      simp only [t, Finset.sum_const, nsmul_eq_mul]
      have hcardR : (2 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hcard
      linarith
    calc
      fbsPrimal maj3 (fun _ => true)
        ≤ fbsDual maj3 (fun _ => true) := fbsPrimal_le_fbsDual _ _
      _ ≤ ∑ i : Fin 3, t i := fbsDual_le_dual ht
      _ = 3 / 2 := by simp [t]; norm_num
  have hge : 3 / 2 ≤ fbsPrimal maj3 (fun _ => true) := by
    let B01 : Finset (Fin 3) := {0, 1}
    let B02 : Finset (Fin 3) := {0, 2}
    let B12 : Finset (Fin 3) := {1, 2}
    have h01 : B01 ∈ sensitiveBlocks maj3 (fun _ => true) := by decide
    have h02 : B02 ∈ sensitiveBlocks maj3 (fun _ => true) := by decide
    have h12 : B12 ∈ sensitiveBlocks maj3 (fun _ => true) := by decide
    let w : Finset (Fin 3) → ℝ := fun B =>
      if B = B01 ∨ B = B02 ∨ B = B12 then 1 / 2 else 0
    have hw : PrimalFeasible maj3 (fun _ => true) w := by
      refine ⟨fun B _ => by simp only [w]; split_ifs <;> norm_num, fun i => ?_⟩
      have hsum_le : ∀ (s t : Finset (Finset (Fin 3))),
          (∀ B ∈ s, B ∉ t → w B = 0) → ∑ B ∈ s, w B ≤ ∑ B ∈ t, w B := by
        intro s t hzero
        rw [← Finset.sum_inter_add_sum_sdiff s t]
        have h0 : ∑ B ∈ s \ t, w B = 0 := Finset.sum_eq_zero fun B hB =>
          hzero B (Finset.mem_sdiff.mp hB).1 (Finset.mem_sdiff.mp hB).2
        rw [h0, add_zero]
        exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          fun B _ _ => by simp only [w]; split_ifs <;> norm_num
      fin_cases i
      · have hsum : ∑ B ∈ (sensitiveBlocks maj3 (fun _ => true)).filter (fun B => (0 : Fin 3) ∈ B), w B
            ≤ ∑ B ∈ ({B01, B02} : Finset (Finset (Fin 3))), w B := by
          refine hsum_le _ _ fun B hB hnot => ?_
          have h0 : (0 : Fin 3) ∈ B := (Finset.mem_filter.mp hB).2
          simp only [w]
          split_ifs with hmem
          · exfalso
            rcases hmem with rfl | rfl | rfl
            · exact hnot (by simp)
            · exact hnot (by simp)
            · revert h0; decide
          · rfl
        have hval : ∑ B ∈ ({B01, B02} : Finset (Finset (Fin 3))), w B = 1 := by
          have hne01 : B01 ≠ B02 := by decide
          rw [Finset.sum_pair hne01]
          simp [w]; norm_num
        exact le_trans hsum (le_of_eq hval)
      · have hsum : ∑ B ∈ (sensitiveBlocks maj3 (fun _ => true)).filter (fun B => (1 : Fin 3) ∈ B), w B
            ≤ ∑ B ∈ ({B01, B12} : Finset (Finset (Fin 3))), w B := by
          refine hsum_le _ _ fun B hB hnot => ?_
          have h1 : (1 : Fin 3) ∈ B := (Finset.mem_filter.mp hB).2
          simp only [w]
          split_ifs with hmem
          · exfalso
            rcases hmem with rfl | rfl | rfl
            · exact hnot (by simp)
            · revert h1; decide
            · exact hnot (by simp)
          · rfl
        have hval : ∑ B ∈ ({B01, B12} : Finset (Finset (Fin 3))), w B = 1 := by
          have hne01 : B01 ≠ B12 := by decide
          rw [Finset.sum_pair hne01]
          simp [w]; norm_num
        exact le_trans hsum (le_of_eq hval)
      · have hsum : ∑ B ∈ (sensitiveBlocks maj3 (fun _ => true)).filter (fun B => (2 : Fin 3) ∈ B), w B
            ≤ ∑ B ∈ ({B02, B12} : Finset (Finset (Fin 3))), w B := by
          refine hsum_le _ _ fun B hB hnot => ?_
          have h2 : (2 : Fin 3) ∈ B := (Finset.mem_filter.mp hB).2
          simp only [w]
          split_ifs with hmem
          · exfalso
            rcases hmem with rfl | rfl | rfl
            · revert h2; decide
            · exact hnot (by simp)
            · exact hnot (by simp)
          · rfl
        have hval : ∑ B ∈ ({B02, B12} : Finset (Finset (Fin 3))), w B = 1 := by
          have hne02 : B02 ≠ B12 := by decide
          rw [Finset.sum_pair hne02]
          simp [w]; norm_num
        exact le_trans hsum (le_of_eq hval)
    have hsub3 : ({B01, B02, B12} : Finset (Finset (Fin 3))) ⊆
        sensitiveBlocks maj3 (fun _ => true) := by
      intro B hB
      simp only [Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl | rfl <;> assumption
    have hsum3 : ∑ B ∈ ({B01, B02, B12} : Finset (Finset (Fin 3))), w B = 3 / 2 := by
      have h1 : B01 ∉ ({B02, B12} : Finset (Finset (Fin 3))) := by decide
      have h2 : B02 ≠ B12 := by decide
      rw [Finset.sum_insert h1, Finset.sum_pair h2]
      simp [w]; norm_num
    calc
      (3 / 2 : ℝ) = ∑ B ∈ ({B01, B02, B12} : Finset (Finset (Fin 3))), w B := hsum3.symm
      _ ≤ ∑ B ∈ sensitiveBlocks maj3 (fun _ => true), w B :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub3 fun B _ _ => by
            simp only [w]; split_ifs <;> norm_num
      _ ≤ fbsPrimal maj3 (fun _ => true) := primal_le_fbsPrimal hw
  linarith

/-- Concrete width-3 majority one-step aggregator on `X = Bool`, `L = id`. -/
def maj3Aggregator : OneStepAggregator Bool 3 id where
  agg x y := if maj3 y = x then some maj3 else none
  sound x y f h := by
    split_ifs at h with heq
    · injection h with hf
      subst hf
      exact heq

/-- Non-vacuity witness for Theorem 4.2: depth-2 debate with `maj3Aggregator` and `ρ = 3 / 2`,
    where any dishonest strategy claiming `false` on `x = true` loses with probability `≥ 4 / 9`. -/
theorem witness_soundness_depth2 (S : Strategy Bool 3 2) :
    (4 / 9 : ℝ) ≤ lossProb maj3Aggregator (3 / 2) true false S := by
  have h := fbs_debate_soundness maj3Aggregator (ρ := (3 / 2 : ℝ)) (by norm_num)
    true false S (by decide)
  have hval : ((3 / 2 : ℝ)⁻¹) ^ 2 = 4 / 9 := by norm_num
  linarith

/-- Concrete depth-2 decomposition tree for `x = true` under `maj3Aggregator`. -/
def witnessTreeDepth2 : DecompositionTree id maj3Aggregator id 2 true :=
  .node true (fun _ => true) maj3 (by decide) fun _ =>
    .node true (fun _ => true) maj3 (by decide) fun _ =>
      .leaf true true rfl

/-- Non-vacuity witness for Theorem 4.1: the depth-2 majority tree is `(3/2)`-FBS-bounded
    and its honest strategy has loss probability `0`. -/
theorem witness_completeness_depth2 :
    lossProb maj3Aggregator (3 / 2) true true (honestStrategy witnessTreeDepth2) = 0 := by
  refine fbs_debate_completeness witnessTreeDepth2 ?_
  refine ⟨by change fbsPrimal maj3 (fun _ => true) ≤ 3 / 2; rw [fbsPrimal_maj3_allTrue],
    fun _ => ⟨by change fbsPrimal maj3 (fun _ => true) ≤ 3 / 2; rw [fbsPrimal_maj3_allTrue],
      fun _ => trivial⟩⟩


/-! ### 7. Randomized (mixed) Alice strategies -/

/-- A finite mixed strategy for Alice: a finite probability distribution over deterministic
    adaptive strategies `Strategy X q d`. Since a deterministic adaptive `Strategy` already
    branches on Bob's sampled child at every level, a distribution over such strategies is exactly
    a randomized strategy with perfect recall in a finite game (mixed = behavioral by Kuhn). -/
structure MixedStrategy (X : Type*) (q : ℕ) (d : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  prob : ι → ℝ
  prob_nonneg : ∀ r : ι, 0 ≤ prob r
  prob_sum : ∑ r : ι, prob r = 1
  strat : ι → Strategy X q d

attribute [instance] MixedStrategy.fintype

/-- Probability that Alice loses under the mixed strategy `μ`. -/
noncomputable def mixedLossProb {X : Type*} {q d : ℕ} {L : X → Bool}
    (M : OneStepAggregator X q L) (ρ : ℝ) (x : X) (a : Bool) (μ : MixedStrategy X q d) : ℝ :=
  ∑ r : μ.ι, μ.prob r * lossProb M ρ x a (μ.strat r)

/-- **Theorem 4.2 for randomized Alice.** If `1 ≤ ρ` and Alice's top-level claim is wrong,
    then for every finite mixed strategy `μ`, Alice loses with probability at least `ρ⁻ᵈ`. -/
theorem fbs_debate_soundness_mixed {X : Type*} {q d : ℕ} {L : X → Bool}
    (M : OneStepAggregator X q L) {ρ : ℝ} (hρ : 1 ≤ ρ) (x : X) (a : Bool)
    (μ : MixedStrategy X q d) (hne : a ≠ L x) :
    (ρ⁻¹) ^ d ≤ mixedLossProb M ρ x a μ := by
  calc
    (ρ⁻¹) ^ d = ∑ r : μ.ι, μ.prob r * (ρ⁻¹) ^ d := by
        rw [← Finset.sum_mul, μ.prob_sum, one_mul]
    _ ≤ ∑ r : μ.ι, μ.prob r * lossProb M ρ x a (μ.strat r) :=
        Finset.sum_le_sum fun r _ =>
          mul_le_mul_of_nonneg_left
            (fbs_debate_soundness M hρ x a (μ.strat r) hne) (μ.prob_nonneg r)
    _ = mixedLossProb M ρ x a μ := rfl

/-- Non-vacuity: the depth-2 majority witness also applies to every mixed strategy. -/
theorem witness_soundness_mixed_depth2 (μ : MixedStrategy Bool 3 2) :
    (4 / 9 : ℝ) ≤ mixedLossProb maj3Aggregator (3 / 2) true false μ := by
  have h := fbs_debate_soundness_mixed maj3Aggregator (ρ := (3 / 2 : ℝ)) (by norm_num)
    true false μ (by decide)
  have hval : ((3 / 2 : ℝ)⁻¹) ^ 2 = 4 / 9 := by norm_num
  linarith

end SensitiveDebate.FBSDebate
