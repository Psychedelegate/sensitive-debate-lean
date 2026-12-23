import SensitiveDebate.FBSDebate

/-!
# FBS Debate — Section 5 Instance-Wise Lower Bound

Formalizes Section 5 of:

  Li, Xun, Chen, and Brown-Cohen,
  "How to Have a Sensitive Debate" (arXiv:2610.02557).

## What is proved (zero `sorry`, standard axioms only)
1. **Lemma 5.2 (`exists_light_sensitive_block`)**:
   For any Boolean function `f : (Fin n → Bool) → Bool`, input `z`, and `0 < fbsPrimal f z`,
   every probability distribution `p : Fin n → ℝ` admits a sensitive block `H ∈ sensitiveBlocks f z`
   with `∑ i ∈ H, p i ≤ (fbsPrimal f z)⁻¹`.
2. **Visible Decomposition Trees & Collapsed Boolean Function**:
   - `VisibleTree Q q d` (extractable from `DecompositionTree` via `DecompositionTree.toVisibleTree`).
   - Bottom-up evaluation `VisibleTree.eval O`, leaf-query indexing `VisibleTree.leafQuery : Fin (q ^ d) → Q`,
     and collapsed function `VisibleTree.collapsedFn : (Fin (q ^ d) → Bool) → Bool` satisfying
     `T.eval O = T.collapsedFn (fun ℓ => O (T.leafQuery ℓ))`.
3. **Lemma 5.4 (`fbs_tree_composition_lower_bound`)**:
   If `1 ≤ ρ` and every internal node `u` of `T` has `ρ ≤ fbsPrimal φ_u z^u` at the child values
   induced by `O_Y`, then `ρ ^ d ≤ fbsPrimal T.collapsedFn (fun ℓ => O_Y (T.leafQuery ℓ))`.
   (Proved by induction on `d` via `exists_light_sensitive_block` and `exists_sampling_dist_exact`
   from `SensitiveDebate.FBSDebate`.)
4. **Adaptive Randomized Checkers & Theorem 5.3 (`collapsed_function_lower_bound`)**:
   - `DetChecker Q m`: deterministic `m`-query adaptive decision tree over oracle `O : Q → Bool`.
   - `RandChecker Q m`: finite probability distribution over `DetChecker Q m` (capturing arbitrary
     finite-randomness adaptive checkers and fixed-strategy communication with Alice).
   - Coupling lemma (`DetChecker.run_eq_of_agree_on_queried`) and expected-query bound.
   - **Theorem 5.3**: When `0 < fbsPrimal T.collapsedFn α_Y` and `Function.Injective T.leafQuery`,
     for every `V : RandChecker Q m`, there exists an oracle `O_N : Q → Bool` flipping the root
     value (`T.eval O_N ≠ T.eval O_Y`) with
     `|V.acceptProb O_Y - V.acceptProb O_N| ≤ min 1 ((m : ℝ) / fbsPrimal T.collapsedFn α_Y)`.
5. **Theorem 5.1 (`fbs_debate_lower_bound`) & Query-Complexity Corollary (`fbs_debate_query_lower_bound`)**:
   - **Theorem 5.1**: Under `1 ≤ ρ`, `Function.Injective T.leafQuery`, and local `fbs ≥ ρ` at
     every internal node under `O_Y`, for every `V : RandChecker Q m`, there exists `O_N` with
     `T.eval O_N ≠ T.eval O_Y` and
     `|V.acceptProb O_Y - V.acceptProb O_N| ≤ min 1 ((m : ℝ) * ρ⁻¹ ^ d)`.
   - **Query-Complexity Corollary**: If `V` outputs `T.eval O` with probability `≥ 1 - ε` under
     every oracle `O`, then `(1 - 2 * ε) * ρ ^ d ≤ (m : ℝ)`.
6. **Concrete Non-Vacuity Witness**:
   Depth-2, width-3 majority tree on `Q = Fin 9` at `O_Y = fun _ => true` with `ρ = 3 / 2`,
   giving `9 / 4 ≤ fbsPrimal` and distinguishing advantage `≤ min 1 (m * (4 / 9))` (in particular
   `≤ 4 / 9` for any 1-query adaptive checker).
-/

namespace SensitiveDebate.FBSDebate

open Finset

/-! ### 1. Lemma 5.2 (A light sensitive block) -/

/-- **Lemma 5.2 (A light sensitive block)** from arXiv:2610.02557.
    If `0 < fbsPrimal f z`, then every probability distribution `p` on `Fin n` admits a
    sensitive block `H ∈ sensitiveBlocks f z` of `p`-mass at most `(fbsPrimal f z)⁻¹`. -/
theorem exists_light_sensitive_block {n : ℕ} {f : (Fin n → Bool) → Bool} {z : Fin n → Bool}
    (hR : 0 < fbsPrimal f z) {p : Fin n → ℝ} (hp : IsProbDist p) :
    ∃ H ∈ sensitiveBlocks f z, ∑ i ∈ H, p i ≤ (fbsPrimal f z)⁻¹ := by
  classical
  have hS : (sensitiveBlocks f z).Nonempty := by
    by_contra hE
    have hEmpty : sensitiveBlocks f z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hE
    linarith [fbsPrimal_eq_zero_of_empty hEmpty]
  set S := sensitiveBlocks f z
  set R := fbsPrimal f z
  -- Take a block H0 ∈ S minimizing ∑_{i ∈ H} p i
  obtain ⟨H0, hH0, hmin⟩ := Finset.exists_min_image S (fun H => ∑ i ∈ H, p i) hS
  refine ⟨H0, hH0, ?_⟩
  set m := ∑ i ∈ H0, p i
  -- Show m ≤ R⁻¹ by contradiction: if R⁻¹ < m, then m > 0 and 1 / m < R, so some primal feasible w has sum > 1 / m
  by_contra hgt
  push Not at hgt
  have hm_pos : 0 < m := lt_trans (inv_pos.mpr hR) hgt
  have hinv_lt : m⁻¹ < R := by
    rw [inv_lt_comm₀ hm_pos hR]
    exact hgt
  obtain ⟨v, ⟨w, hw, rfl⟩, hv⟩ := exists_lt_of_lt_csSup (fbsPrimal_set_nonempty f z) hinv_lt
  have h1 : (∑ H ∈ S, w H) * m ≤ 1 := by
    calc
      (∑ H ∈ S, w H) * m
        = ∑ H ∈ S, w H * m := Finset.sum_mul _ _ _
      _ ≤ ∑ H ∈ S, w H * ∑ i ∈ H, p i := by
          refine Finset.sum_le_sum fun H hH =>
            mul_le_mul_of_nonneg_left (hmin H hH) (hw.1 H hH)
      _ = ∑ H ∈ S, ∑ i ∈ H, w H * p i := by
          refine Finset.sum_congr rfl fun H _ => Finset.mul_sum _ _ _
      _ = ∑ i : Fin n, ∑ H ∈ S.filter (fun H => i ∈ H), w H * p i :=
          sum_filter_mem_comm S (fun H i => w H * p i)
      _ = ∑ i : Fin n, (∑ H ∈ S.filter (fun H => i ∈ H), w H) * p i := by
          refine Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      _ ≤ ∑ i : Fin n, 1 * p i := by
          refine Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_right (hw.2 i) (hp.1 i)
      _ = 1 := by simp [hp.2]
  have h2 : 1 < (∑ H ∈ S, w H) * m := by
    have := mul_lt_mul_of_pos_right hv hm_pos
    rwa [inv_mul_cancel₀ (ne_of_gt hm_pos)] at this
  linarith

/-! ### 2. Visible trees, leaf indexing, and collapsed Boolean function -/

/-- A depth-`d`, width-`q` visible decomposition tree storing only the leaf queries `Q`
    and internal local Boolean aggregators `φ : (Fin q → Bool) → Bool`. -/
inductive VisibleTree (Q : Type*) (q : ℕ) : ℕ → Type _
  | leaf (query : Q) : VisibleTree Q q 0
  | node {d : ℕ} (φ : (Fin q → Bool) → Bool) (children : Fin q → VisibleTree Q q d) :
      VisibleTree Q q (d + 1)

/-- Extract the visible tree from a `DecompositionTree`. -/
def DecompositionTree.toVisibleTree {X Q : Type*} {q : ℕ} {L : X → Bool}
    {M : OneStepAggregator X q L} {O : Q → Bool} :
    ∀ {d : ℕ} {x : X}, DecompositionTree L M O d x → VisibleTree Q q d
  | 0, _, .leaf _ query _ => .leaf query
  | _ + 1, _, .node _ _ f _ subtrees => .node f (fun i => (subtrees i).toVisibleTree)

/-- Bottom-up evaluation `val_O(T)` of a visible tree under oracle `O : Q → Bool`. -/
def VisibleTree.eval {Q : Type*} {q : ℕ} (O : Q → Bool) :
    ∀ {d : ℕ}, VisibleTree Q q d → Bool
  | 0, .leaf query => O query
  | _ + 1, .node φ children => φ (fun i => (children i).eval O)

/-- Canonical bijection `Fin (q ^ d) × Fin q ≃ Fin (q ^ (d + 1))`. -/
def leafEquivStep (q d : ℕ) : Fin (q ^ d) × Fin q ≃ Fin (q ^ (d + 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.pow_succ q d).symm)

/-- Map a leaf index `ℓ : Fin (q ^ d)` to its oracle query string in `T`. -/
def VisibleTree.leafQuery {Q : Type*} {q : ℕ} :
    ∀ {d : ℕ}, VisibleTree Q q d → Fin (q ^ d) → Q
  | 0, .leaf query, _ => query
  | d + 1, .node _ children, ℓ =>
      let p := (leafEquivStep q d).symm ℓ
      (children p.2).leafQuery p.1

/-- The collapsed Boolean function `F_T : (Fin (q ^ d) → Bool) → Bool` computed by `T`. -/
def VisibleTree.collapsedFn {Q : Type*} {q : ℕ} :
    ∀ {d : ℕ}, VisibleTree Q q d → (Fin (q ^ d) → Bool) → Bool
  | 0, .leaf _, α => α ⟨0, by simp⟩
  | d + 1, .node φ children, α =>
      φ (fun i => (children i).collapsedFn (fun j => α (leafEquivStep q d (j, i))))

/-- Bottom-up evaluation under `O` agrees with evaluating `collapsedFn` on the leaf queries. -/
lemma VisibleTree.eval_eq_collapsedFn {Q : Type*} {q : ℕ} (O : Q → Bool) :
    ∀ {d : ℕ} (T : VisibleTree Q q d),
      T.eval O = T.collapsedFn (fun ℓ => O (T.leafQuery ℓ))
  | 0, .leaf query => rfl
  | d + 1, .node φ children => by
      simp only [VisibleTree.eval, VisibleTree.collapsedFn]
      congr 1
      ext i
      rw [(children i).eval_eq_collapsedFn O]
      congr 1
      ext j
      simp [VisibleTree.leafQuery]

/-- Every internal node `u` of `T` has local `fbs ≥ ρ` at the child values induced by `O`. -/
def VisibleTree.LocalFBSAtLeast {Q : Type*} {q : ℕ} (O : Q → Bool) (ρ : ℝ) :
    ∀ {d : ℕ}, VisibleTree Q q d → Prop
  | 0, .leaf _ => True
  | _ + 1, .node φ children =>
      ρ ≤ fbsPrimal φ (fun i => (children i).eval O) ∧
      ∀ i : Fin q, (children i).LocalFBSAtLeast O ρ

/-! ### 3. Lemma 5.4 (Depth composition of FBS) -/

/-- Inductive step for Lemma 5.4: every probability distribution on `Fin (q ^ d)` admits a
    sensitive block of `collapsedFn` at `α_O` of mass at most `ρ⁻¹ ^ d`. -/
lemma exists_light_block_tree {Q : Type*} {q : ℕ} (O : Q → Bool) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ∀ {d : ℕ} (T : VisibleTree Q q d),
      T.LocalFBSAtLeast O ρ →
      ∀ (p : Fin (q ^ d) → ℝ), IsProbDist p →
        ∃ H ∈ sensitiveBlocks T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)),
          ∑ ℓ ∈ H, p ℓ ≤ ρ⁻¹ ^ d
  | 0, .leaf query, _, p, hp => by
      refine ⟨Finset.univ, ?_, ?_⟩
      · rw [mem_sensitiveBlocks]
        simp only [VisibleTree.collapsedFn, VisibleTree.leafQuery, flipBlock, Finset.mem_univ, ↓reduceIte]
        cases O query <;> simp
      · rw [pow_zero (a := ρ⁻¹)]
        exact le_of_eq hp.2
  | d + 1, .node φ children, hlocal, p, hp => by
      classical
      obtain ⟨hφ, hchild⟩ := hlocal
      have hρ_pos : 0 < ρ := by linarith
      have hφ_pos : 0 < fbsPrimal φ (fun i => (children i).eval O) := lt_of_lt_of_le hρ_pos hφ
      -- Marginal distribution p_bar on Fin q: p_bar i = ∑ j : Fin (q ^ d), p (leafEquivStep q d (j, i))
      let p_bar : Fin q → ℝ := fun i => ∑ j : Fin (q ^ d), p (leafEquivStep q d (j, i))
      have hp_bar : IsProbDist p_bar := by
        refine ⟨fun i => Finset.sum_nonneg fun j _ => hp.1 _, ?_⟩
        calc
          ∑ i : Fin q, ∑ j : Fin (q ^ d), p (leafEquivStep q d (j, i))
            = ∑ x : Fin (q ^ d) × Fin q, p (leafEquivStep q d x) := by
                rw [Fintype.sum_prod_type_right]
          _ = ∑ ℓ : Fin (q ^ (d + 1)), p ℓ := Equiv.sum_comp (leafEquivStep q d) p
          _ = 1 := hp.2
      -- Apply Lemma 5.2 at the root
      obtain ⟨J, hJ, hJmass⟩ := exists_light_sensitive_block hφ_pos hp_bar
      have hJmass' : ∑ i ∈ J, p_bar i ≤ ρ⁻¹ :=
        le_trans hJmass (inv_anti₀ hρ_pos hφ)
      -- Since 1 ≤ ρ ≤ fbsPrimal φ ..., q > 0; wait: we only need q ^ d > 0 to pick a fallback dist when p_bar i = 0!
      have hqd_pos : 0 < q ^ d := by
        have hSroot : (sensitiveBlocks φ (fun i => (children i).eval O)).Nonempty := by
          by_contra hE
          have hEmpty : sensitiveBlocks φ (fun i => (children i).eval O) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hE
          linarith [fbsPrimal_eq_zero_of_empty hEmpty]
        obtain ⟨B0, hB0⟩ := hSroot
        obtain ⟨i0, _⟩ := nonempty_of_mem_sensitiveBlocks hB0
        exact Nat.pow_pos (Fin.pos i0)
      -- For each i : Fin q, apply IH to conditional distribution p_cond i on Fin (q ^ d)
      have hsub_exists : ∀ i : Fin q,
          ∃ Hi ∈ sensitiveBlocks (children i).collapsedFn (fun j => O ((children i).leafQuery j)),
            ∑ j ∈ Hi, p (leafEquivStep q d (j, i)) ≤ p_bar i * ρ⁻¹ ^ d := by
        intro i
        let p_cond : Fin (q ^ d) → ℝ :=
          if p_bar i = 0 then
            fun j => if j = ⟨0, hqd_pos⟩ then 1 else 0
          else
            fun j => p (leafEquivStep q d (j, i)) / p_bar i
        have hp_cond : IsProbDist p_cond := by
          by_cases h0 : p_bar i = 0
          · refine ⟨fun j => by simp only [p_cond, h0, ↓reduceIte]; split_ifs <;> norm_num, ?_⟩
            simp [p_cond, h0]
          · simp only [p_cond, h0, ↓reduceIte]
            have hpos : 0 < p_bar i := lt_of_le_of_ne (hp_bar.1 i) (Ne.symm h0)
            refine ⟨fun j => div_nonneg (hp.1 _) (le_of_lt hpos), ?_⟩
            rw [← Finset.sum_div, div_self h0]
        obtain ⟨Hi, hHi, hHimass⟩ :=
          exists_light_block_tree O hρ (children i) (hchild i) p_cond hp_cond
        refine ⟨Hi, hHi, ?_⟩
        by_cases h0 : p_bar i = 0
        · have hall0 : ∀ j : Fin (q ^ d), p (leafEquivStep q d (j, i)) = 0 := fun j =>
            (Finset.sum_eq_zero_iff_of_nonneg fun k _ => hp.1 _).mp h0 j (Finset.mem_univ j)
          simp [h0, hall0]
        · have hpos : 0 < p_bar i := lt_of_le_of_ne (hp_bar.1 i) (Ne.symm h0)
          simp only [p_cond, h0, ↓reduceIte] at hHimass
          rw [← Finset.sum_div, div_le_iff₀ hpos] at hHimass
          linarith
      choose Hi hHi_sens hHi_mass using hsub_exists
      -- Combine H = ⋃_{i ∈ J} (Hi i).map (j ↦ leafEquivStep q d (j, i))
      let H : Finset (Fin (q ^ (d + 1))) :=
        Finset.univ.filter fun ℓ =>
          let pr := (leafEquivStep q d).symm ℓ
          pr.2 ∈ J ∧ pr.1 ∈ Hi pr.2
      refine ⟨H, ?_, ?_⟩
      · -- Show H is sensitive for T.collapsedFn at α_O
        rw [mem_sensitiveBlocks]
        have hchild_flip :
            (fun i => (children i).collapsedFn
              (fun j => flipBlock (fun ℓ => O ((VisibleTree.node φ children).leafQuery ℓ)) H
                (leafEquivStep q d (j, i)))) =
            flipBlock (fun i => (children i).eval O) J := by
          ext i
          by_cases hi : i ∈ J
          · -- For i ∈ J, flipping H restricts to flipping Hi i on child i
            have hfl :
                (fun j => flipBlock (fun ℓ => O ((VisibleTree.node φ children).leafQuery ℓ)) H
                  (leafEquivStep q d (j, i))) =
                flipBlock (fun j => O ((children i).leafQuery j)) (Hi i) := by
              ext j
              simp [H, flipBlock, VisibleTree.leafQuery, hi]
            rw [hfl]
            have hsens_i := (mem_sensitiveBlocks.mp (hHi_sens i))
            rw [← (children i).eval_eq_collapsedFn O] at hsens_i
            simp only [flipBlock, hi, ↓reduceIte]
            cases hc1 : (children i).collapsedFn (flipBlock (fun j => O ((children i).leafQuery j)) (Hi i)) <;>
              cases hc2 : (children i).eval O <;> simp_all
          · -- For i ∉ J, H does not touch child i
            have hfl :
                (fun j => flipBlock (fun ℓ => O ((VisibleTree.node φ children).leafQuery ℓ)) H
                  (leafEquivStep q d (j, i))) =
                fun j => O ((children i).leafQuery j) := by
              ext j
              simp [H, flipBlock, VisibleTree.leafQuery, hi]
            rw [hfl, ← (children i).eval_eq_collapsedFn O]
            simp [flipBlock, hi]
        have hroot_eval :
            (VisibleTree.node φ children).collapsedFn (fun ℓ => O ((VisibleTree.node φ children).leafQuery ℓ)) =
            φ (fun i => (children i).eval O) := by
          rw [← (VisibleTree.node φ children).eval_eq_collapsedFn O]
          rfl
        rw [hroot_eval]
        simp only [VisibleTree.collapsedFn]
        rw [hchild_flip]
        exact mem_sensitiveBlocks.mp hJ
      · -- Bound ∑_{ℓ ∈ H} p ℓ ≤ ρ⁻¹ ^ (d + 1)
        have hsumH : ∑ ℓ ∈ H, p ℓ = ∑ i ∈ J, ∑ j ∈ Hi i, p (leafEquivStep q d (j, i)) := by
          calc
            ∑ ℓ ∈ H, p ℓ
              = ∑ ℓ : Fin (q ^ (d + 1)), if ℓ ∈ H then p ℓ else 0 := by
                  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            _ = ∑ x : Fin (q ^ d) × Fin q,
                  if leafEquivStep q d x ∈ H then p (leafEquivStep q d x) else 0 :=
                  (Equiv.sum_comp (leafEquivStep q d) _).symm
            _ = ∑ i : Fin q, ∑ j : Fin (q ^ d),
                  if i ∈ J ∧ j ∈ Hi i then p (leafEquivStep q d (j, i)) else 0 := by
                  rw [Fintype.sum_prod_type_right]
                  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
                  simp [H]
            _ = ∑ i ∈ J, ∑ j ∈ Hi i, p (leafEquivStep q d (j, i)) := by
                  symm
                  rw [← Finset.univ_inter J, ← Finset.filter_mem_eq_inter, Finset.sum_filter]
                  refine Finset.sum_congr rfl fun i _ => ?_
                  by_cases hi : i ∈ J
                  · simp [hi, Finset.sum_ite_mem]
                  · simp [hi]
        rw [hsumH]
        have hinv_nonneg : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (le_of_lt hρ_pos)
        calc
          ∑ i ∈ J, ∑ j ∈ Hi i, p (leafEquivStep q d (j, i))
            ≤ ∑ i ∈ J, p_bar i * ρ⁻¹ ^ d :=
                Finset.sum_le_sum fun i _ => hHi_mass i
          _ = (∑ i ∈ J, p_bar i) * ρ⁻¹ ^ d := (Finset.sum_mul _ _ _).symm
          _ ≤ ρ⁻¹ * ρ⁻¹ ^ d :=
                mul_le_mul_of_nonneg_right hJmass' (pow_nonneg hinv_nonneg d)
          _ = ρ⁻¹ ^ (d + 1) := (pow_succ' _ _).symm

/-- **Lemma 5.4** from arXiv:2610.02557.
    If `1 ≤ ρ` and every internal node `u` of `T` satisfies `ρ ≤ fbsPrimal φ_u z^u` at the
    child values induced by `O`, then `ρ ^ d ≤ fbsPrimal T.collapsedFn α_O`. -/
theorem fbs_tree_composition_lower_bound {Q : Type*} {q : ℕ} (O : Q → Bool) {ρ : ℝ} (hρ : 1 ≤ ρ)
    {d : ℕ} (T : VisibleTree Q q d) (hlocal : T.LocalFBSAtLeast O ρ) :
    ρ ^ d ≤ fbsPrimal T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)) := by
  have hρ_pos : 0 < ρ := by linarith
  -- First show Fin (q ^ d) is nonempty so a probability distribution exists, hence sensitiveBlocks is nonempty
  have hqd_pos : 0 < q ^ d := by
    cases d with
    | zero => simp
    | succ d' =>
      cases T with
      | node φ children =>
        obtain ⟨hφ, _⟩ := hlocal
        have hSroot : (sensitiveBlocks φ (fun i => (children i).eval O)).Nonempty := by
          by_contra hE
          have hEmpty : sensitiveBlocks φ (fun i => (children i).eval O) = ∅ :=
            Finset.not_nonempty_iff_eq_empty.mp hE
          linarith [fbsPrimal_eq_zero_of_empty hEmpty]
        obtain ⟨B0, hB0⟩ := hSroot
        obtain ⟨i0, _⟩ := nonempty_of_mem_sensitiveBlocks hB0
        exact Nat.pow_pos (Fin.pos i0)
  have hS : (sensitiveBlocks T.collapsedFn (fun ℓ => O (T.leafQuery ℓ))).Nonempty := by
    let p0 : Fin (q ^ d) → ℝ := fun ℓ => if ℓ = ⟨0, hqd_pos⟩ then 1 else 0
    have hp0 : IsProbDist p0 := ⟨fun _ => by dsimp only [p0]; split_ifs <;> norm_num, by simp [p0]⟩
    obtain ⟨H, hH, _⟩ := exists_light_block_tree O hρ T hlocal p0 hp0
    exact ⟨H, hH⟩
  -- Use exact sampling distribution p* from FBSDebate.lean (LP strong duality!)
  obtain ⟨pStar, hpStar, hhit⟩ :=
    exists_sampling_dist_exact T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)) hS
  obtain ⟨H, hH, hmass⟩ := exists_light_block_tree O hρ T hlocal pStar hpStar
  have hVpos : 0 < fbsPrimal T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)) :=
    lt_of_lt_of_le zero_lt_one (one_le_fbsPrimal_of_nonempty hS)
  have hinv : (fbsPrimal T.collapsedFn (fun ℓ => O (T.leafQuery ℓ)))⁻¹ ≤ (ρ ^ d)⁻¹ := by
    rw [← inv_pow]
    exact le_trans (hhit H hH) hmass
  exact (inv_le_inv₀ hVpos (pow_pos hρ_pos d)).mp hinv

/-! ### 4. Adaptive randomized checkers, Theorem 5.3 & Theorem 5.1 -/

/-- A deterministic adaptive oracle checker making at most `m` queries to `O : Q → Bool`. -/
inductive DetChecker (Q : Type*) : ℕ → Type _
  | output {m : ℕ} (b : Bool) : DetChecker Q m
  | query {m : ℕ} (s : Q) (next : Bool → DetChecker Q m) : DetChecker Q (m + 1)

/-- Run a deterministic adaptive checker against oracle `O`. -/
def DetChecker.run {Q : Type*} : ∀ {m : ℕ}, DetChecker Q m → (Q → Bool) → Bool
  | _, .output b, _ => b
  | _, .query s next, O => (next (O s)).run O

/-- Finite set of oracle strings queried by `C` when executed on oracle `O`. -/
def DetChecker.queriedSet {Q : Type*} [DecidableEq Q] :
    ∀ {m : ℕ}, DetChecker Q m → (Q → Bool) → Finset Q
  | _, .output _, _ => ∅
  | _, .query s next, O => insert s ((next (O s)).queriedSet O)

lemma DetChecker.card_queriedSet_le {Q : Type*} [DecidableEq Q] :
    ∀ {m : ℕ} (C : DetChecker Q m) (O : Q → Bool), (C.queriedSet O).card ≤ m
  | _, .output _, _ => by simp [DetChecker.queriedSet]
  | m + 1, .query s next, O => by
      simp only [DetChecker.queriedSet]
      calc
        (insert s ((next (O s)).queriedSet O)).card
          ≤ ((next (O s)).queriedSet O).card + 1 := Finset.card_insert_le _ _
        _ ≤ m + 1 := Nat.add_le_add_right ((next (O s)).card_queriedSet_le O) 1

/-- Coupling lemma: if two oracles agree on every string queried under `O1`,
    the deterministic checker outputs the exact same bit on both oracles. -/
lemma DetChecker.run_eq_of_agree_on_queried {Q : Type*} [DecidableEq Q] :
    ∀ {m : ℕ} (C : DetChecker Q m) {O1 O2 : Q → Bool},
      (∀ s ∈ C.queriedSet O1, O1 s = O2 s) → C.run O1 = C.run O2
  | _, .output _, _, _, _ => rfl
  | _, .query s next, O1, O2, hagree => by
      simp only [DetChecker.run]
      have hs : O1 s = O2 s := hagree s (Finset.mem_insert_self s _)
      rw [← hs]
      exact (next (O1 s)).run_eq_of_agree_on_queried fun t ht =>
        hagree t (Finset.mem_insert_of_mem ht)

/-- A randomized `m`-query adaptive checker: a finite probability distribution over
    deterministic `m`-query adaptive checkers (representing the joint random tapes of the
    checker and fixed-strategy Alice). -/
structure RandChecker (Q : Type*) (m : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  prob : ι → ℝ
  prob_nonneg : ∀ r : ι, 0 ≤ prob r
  prob_sum : ∑ r : ι, prob r = 1
  det : ι → DetChecker Q m

attribute [instance] RandChecker.fintype

/-- Probability that randomized checker `V` accepts (outputs `true`) under oracle `O`. -/
def RandChecker.acceptProb {Q : Type*} {m : ℕ} (V : RandChecker Q m) (O : Q → Bool) : ℝ :=
  ∑ r : V.ι, if (V.det r).run O = true then V.prob r else 0

/-- Probability that randomized checker `V` queries string `s` under oracle `O`. -/
def RandChecker.queryProb {Q : Type*} [DecidableEq Q] {m : ℕ}
    (V : RandChecker Q m) (O : Q → Bool) (s : Q) : ℝ :=
  ∑ r : V.ι, if s ∈ (V.det r).queriedSet O then V.prob r else 0

lemma RandChecker.acceptProb_nonneg {Q : Type*} {m : ℕ} (V : RandChecker Q m) (O : Q → Bool) :
    0 ≤ V.acceptProb O :=
  Finset.sum_nonneg fun r _ => by split_ifs <;> [exact V.prob_nonneg r; exact le_rfl]

lemma RandChecker.acceptProb_le_one {Q : Type*} {m : ℕ} (V : RandChecker Q m) (O : Q → Bool) :
    V.acceptProb O ≤ 1 := by
  calc
    V.acceptProb O
      ≤ ∑ r : V.ι, V.prob r :=
          Finset.sum_le_sum fun r _ => by split_ifs <;> [exact le_rfl; exact V.prob_nonneg r]
    _ = 1 := V.prob_sum

lemma RandChecker.queryProb_nonneg {Q : Type*} [DecidableEq Q] {m : ℕ}
    (V : RandChecker Q m) (O : Q → Bool) (s : Q) :
    0 ≤ V.queryProb O s :=
  Finset.sum_nonneg fun r _ => by split_ifs <;> [exact V.prob_nonneg r; exact le_rfl]

/-- Expected number of distinct leaf queries made by `V` under `O` is at most `m`. -/
lemma RandChecker.sum_leafQuery_queryProb_le {Q : Type*} [DecidableEq Q] {q d m : ℕ}
    (V : RandChecker Q m) (T : VisibleTree Q q d) (hinj : Function.Injective T.leafQuery)
    (O : Q → Bool) :
    ∑ ℓ : Fin (q ^ d), V.queryProb O (T.leafQuery ℓ) ≤ (m : ℝ) := by
  classical
  calc
    ∑ ℓ : Fin (q ^ d), V.queryProb O (T.leafQuery ℓ)
      = ∑ r : V.ι, ∑ ℓ : Fin (q ^ d),
          if T.leafQuery ℓ ∈ (V.det r).queriedSet O then V.prob r else 0 := Finset.sum_comm
    _ = ∑ r : V.ι,
          ((Finset.univ.filter fun ℓ : Fin (q ^ d) =>
              T.leafQuery ℓ ∈ (V.det r).queriedSet O).card : ℝ) * V.prob r := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ r : V.ι, (m : ℝ) * V.prob r := by
          refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (V.prob_nonneg r)
          have hcard :
              (Finset.univ.filter fun ℓ : Fin (q ^ d) =>
                T.leafQuery ℓ ∈ (V.det r).queriedSet O).card ≤ m := by
            calc
              (Finset.univ.filter fun ℓ : Fin (q ^ d) =>
                T.leafQuery ℓ ∈ (V.det r).queriedSet O).card
                = ((Finset.univ.filter fun ℓ : Fin (q ^ d) =>
                    T.leafQuery ℓ ∈ (V.det r).queriedSet O).image T.leafQuery).card :=
                    (Finset.card_image_of_injective _ hinj).symm
              _ ≤ ((V.det r).queriedSet O).card := by
                    refine Finset.card_le_card ?_
                    intro s hs
                    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.mp hs
                    exact (Finset.mem_filter.mp hℓ).2
              _ ≤ m := (V.det r).card_queriedSet_le O
          exact_mod_cast hcard
    _ = (m : ℝ) * ∑ r : V.ι, V.prob r := (Finset.mul_sum _ _ _).symm
    _ = (m : ℝ) := by rw [V.prob_sum, mul_one]

/-- Coupling + union bound: if `O1` and `O2` agree outside `H.image T.leafQuery`,
    then `|V.acceptProb O1 - V.acceptProb O2| ≤ ∑ ℓ ∈ H, V.queryProb O1 (T.leafQuery ℓ)`. -/
lemma RandChecker.abs_acceptProb_sub_le_sum_queryProb {Q : Type*} [DecidableEq Q] {q d m : ℕ}
    (V : RandChecker Q m) (T : VisibleTree Q q d) (H : Finset (Fin (q ^ d)))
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
          · -- Since runs differ, coupling gives some ℓ ∈ H queried under O1
            have hex : ∃ ℓ ∈ H, T.leafQuery ℓ ∈ (V.det r).queriedSet O1 := by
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

/-- **Theorem 5.3 (Collapsed-function lower bound)** from arXiv:2610.02557.
    Assume `0 < fbsPrimal T.collapsedFn α_Y` and leaf queries are pairwise distinct.
    Then for every `m`-query adaptive randomized checker `V`, there exists an oracle `O_N`
    such that `T.eval O_N ≠ T.eval O_Y` and
    `|V.acceptProb O_Y - V.acceptProb O_N| ≤ min 1 ((m : ℝ) / fbsPrimal T.collapsedFn α_Y)`. -/
theorem collapsed_function_lower_bound {Q : Type*} [DecidableEq Q] {q d m : ℕ}
    (T : VisibleTree Q q d) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool)
    (hR : 0 < fbsPrimal T.collapsedFn (fun ℓ => O_Y (T.leafQuery ℓ)))
    (V : RandChecker Q m) :
    ∃ O_N : Q → Bool,
      T.eval O_N ≠ T.eval O_Y ∧
      |V.acceptProb O_Y - V.acceptProb O_N| ≤
        min 1 ((m : ℝ) / fbsPrimal T.collapsedFn (fun ℓ => O_Y (T.leafQuery ℓ))) := by
  classical
  set α_Y : Fin (q ^ d) → Bool := fun ℓ => O_Y (T.leafQuery ℓ)
  set R : ℝ := fbsPrimal T.collapsedFn α_Y
  set Γ : ℝ := ∑ ℓ : Fin (q ^ d), V.queryProb O_Y (T.leafQuery ℓ)
  have hΓ_nonneg : 0 ≤ Γ := Finset.sum_nonneg fun ℓ _ => V.queryProb_nonneg O_Y _
  have hΓ_le_m : Γ ≤ (m : ℝ) := V.sum_leafQuery_queryProb_le T hinj O_Y
  -- Find a sensitive block H with ∑_{ℓ ∈ H} queryProb ≤ m / R
  have hH_exists : ∃ H ∈ sensitiveBlocks T.collapsedFn α_Y,
      ∑ ℓ ∈ H, V.queryProb O_Y (T.leafQuery ℓ) ≤ (m : ℝ) / R := by
    by_cases hΓ0 : Γ = 0
    · have hS : (sensitiveBlocks T.collapsedFn α_Y).Nonempty := by
        by_contra hE
        have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hE
        linarith [fbsPrimal_eq_zero_of_empty hEmpty]
      obtain ⟨H, hH⟩ := hS
      have hall0 : ∀ ℓ : Fin (q ^ d), V.queryProb O_Y (T.leafQuery ℓ) = 0 := fun ℓ =>
        (Finset.sum_eq_zero_iff_of_nonneg fun k _ => V.queryProb_nonneg O_Y _).mp hΓ0 ℓ
          (Finset.mem_univ ℓ)
      refine ⟨H, hH, ?_⟩
      simp only [hall0, Finset.sum_const_zero]
      exact div_nonneg (Nat.cast_nonneg m) (le_of_lt hR)
    · have hΓ_pos : 0 < Γ := lt_of_le_of_ne hΓ_nonneg (Ne.symm hΓ0)
      let p : Fin (q ^ d) → ℝ := fun ℓ => V.queryProb O_Y (T.leafQuery ℓ) / Γ
      have hp : IsProbDist p := by
        refine ⟨fun ℓ => div_nonneg (V.queryProb_nonneg O_Y _) (le_of_lt hΓ_pos), ?_⟩
        simp only [p, ← Finset.sum_div]
        exact div_self hΓ0
      obtain ⟨H, hH, hHmass⟩ := exists_light_sensitive_block hR hp
      refine ⟨H, hH, ?_⟩
      simp only [p, ← Finset.sum_div] at hHmass
      rw [div_le_iff₀ hΓ_pos] at hHmass
      calc
        ∑ ℓ ∈ H, V.queryProb O_Y (T.leafQuery ℓ)
          ≤ R⁻¹ * Γ := hHmass
        _ = Γ / R := by rw [div_eq_inv_mul]
        _ ≤ (m : ℝ) / R := div_le_div_of_nonneg_right hΓ_le_m (le_of_lt hR)
  obtain ⟨H, hH, hHbound⟩ := hH_exists
  -- Define O_N by flipping O_Y on H.image T.leafQuery
  let O_N : Q → Bool := fun s => if s ∈ H.image T.leafQuery then !(O_Y s) else O_Y s
  refine ⟨O_N, ?_, ?_⟩
  · -- Root value flips
    rw [T.eval_eq_collapsedFn O_N, T.eval_eq_collapsedFn O_Y]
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
  · -- Advantage ≤ min 1 (m / R)
    refine le_min ?_ ?_
    · have hY0 := V.acceptProb_nonneg O_Y
      have hY1 := V.acceptProb_le_one O_Y
      have hN0 := V.acceptProb_nonneg O_N
      have hN1 := V.acceptProb_le_one O_N
      rw [abs_le]
      constructor <;> linarith
    · have hagree : ∀ s : Q, (∀ ℓ ∈ H, T.leafQuery ℓ ≠ s) → O_Y s = O_N s := by
        intro s hs
        have hnot : s ∉ H.image T.leafQuery := by
          intro hm
          obtain ⟨ℓ, hℓ, heq⟩ := Finset.mem_image.mp hm
          exact hs ℓ hℓ heq
        simp only [O_N, hnot, ↓reduceIte]
      exact le_trans (V.abs_acceptProb_sub_le_sum_queryProb T H hagree) hHbound

/-- **Theorem 5.1 (Instance-wise lower bound)** from arXiv:2610.02557.
    If `1 ≤ ρ`, leaf queries are pairwise distinct, and every internal node `u` of `T` satisfies
    `ρ ≤ fbsPrimal φ_u z^u` under `O_Y`, then for every `m`-query adaptive randomized checker `V`,
    there exists an oracle `O_N` such that `T.eval O_N ≠ T.eval O_Y` and
    `|V.acceptProb O_Y - V.acceptProb O_N| ≤ min 1 ((m : ℝ) * ρ⁻¹ ^ d)`. -/
theorem fbs_debate_lower_bound {Q : Type*} [DecidableEq Q] {q d m : ℕ}
    (T : VisibleTree Q q d) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hlocal : T.LocalFBSAtLeast O_Y ρ)
    (V : RandChecker Q m) :
    ∃ O_N : Q → Bool,
      T.eval O_N ≠ T.eval O_Y ∧
      |V.acceptProb O_Y - V.acceptProb O_N| ≤ min 1 ((m : ℝ) * ρ⁻¹ ^ d) := by
  have hρ_pos : 0 < ρ := by linarith
  have hρd_pos : 0 < ρ ^ d := pow_pos hρ_pos d
  have hcomp : ρ ^ d ≤ fbsPrimal T.collapsedFn (fun ℓ => O_Y (T.leafQuery ℓ)) :=
    fbs_tree_composition_lower_bound O_Y hρ T hlocal
  have hR_pos : 0 < fbsPrimal T.collapsedFn (fun ℓ => O_Y (T.leafQuery ℓ)) :=
    lt_of_lt_of_le hρd_pos hcomp
  obtain ⟨O_N, hflip, hadv⟩ := collapsed_function_lower_bound T hinj O_Y hR_pos V
  refine ⟨O_N, hflip, le_trans hadv (min_le_min_left 1 ?_)⟩
  calc
    (m : ℝ) / fbsPrimal T.collapsedFn (fun ℓ => O_Y (T.leafQuery ℓ))
      ≤ (m : ℝ) / ρ ^ d :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) hρd_pos hcomp
    _ = (m : ℝ) * ρ⁻¹ ^ d := by rw [div_eq_mul_inv, inv_pow]

/-- **Query-complexity corollary** (Section 5, following Theorem 5.1):
    If an `m`-query adaptive checker outputs `T.eval O` with probability at least `1 - ε`
    under every oracle `O`, then `(1 - 2 * ε) * ρ ^ d ≤ (m : ℝ)`. -/
theorem fbs_debate_query_lower_bound {Q : Type*} [DecidableEq Q] {q d m : ℕ}
    (T : VisibleTree Q q d) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) {ρ ε : ℝ} (hρ : 1 ≤ ρ)
    (hlocal : T.LocalFBSAtLeast O_Y ρ)
    (V : RandChecker Q m)
    (hacc : ∀ O : Q → Bool,
      1 - ε ≤ ∑ r : V.ι, if (V.det r).run O = T.eval O then V.prob r else 0) :
    (1 - 2 * ε) * ρ ^ d ≤ (m : ℝ) := by
  obtain ⟨O_N, hflip, hadv⟩ := fbs_debate_lower_bound T hinj O_Y hρ hlocal V
  have hadv' : |V.acceptProb O_Y - V.acceptProb O_N| ≤ (m : ℝ) * ρ⁻¹ ^ d :=
    le_trans hadv (min_le_right _ _)
  have hsum_compl : ∀ O : Q → Bool,
      (∑ r : V.ι, if (V.det r).run O = false then V.prob r else 0) = 1 - V.acceptProb O := by
    intro O
    have hsplit :
        (∑ r : V.ι, if (V.det r).run O = true then V.prob r else 0) +
        (∑ r : V.ι, if (V.det r).run O = false then V.prob r else 0) = 1 := by
      rw [← Finset.sum_add_distrib]
      trans (∑ r : V.ι, V.prob r)
      · refine Finset.sum_congr rfl fun r _ => ?_
        cases (V.det r).run O <;> simp
      · exact V.prob_sum
    simp only [RandChecker.acceptProb]
    linarith
  have hgap : 1 - 2 * ε ≤ |V.acceptProb O_Y - V.acceptProb O_N| := by
    have hY := hacc O_Y
    have hN := hacc O_N
    cases hOY : T.eval O_Y <;> cases hON : T.eval O_N
    · exact absurd (hOY.trans hON.symm) (Ne.symm hflip)
    · rw [hOY] at hY; rw [hON] at hN
      rw [hsum_compl O_Y] at hY
      change 1 - ε ≤ V.acceptProb O_N at hN
      have : 1 - 2 * ε ≤ V.acceptProb O_N - V.acceptProb O_Y := by linarith
      exact le_trans this (by rw [abs_sub_comm]; exact le_abs_self _)
    · rw [hOY] at hY; rw [hON] at hN
      rw [hsum_compl O_N] at hN
      change 1 - ε ≤ V.acceptProb O_Y at hY
      have : 1 - 2 * ε ≤ V.acceptProb O_Y - V.acceptProb O_N := by linarith
      exact le_trans this (le_abs_self _)
    · exact absurd (hOY.trans hON.symm) (Ne.symm hflip)
  have hρ_pos : 0 < ρ := by linarith
  have hρd_pos : 0 < ρ ^ d := pow_pos hρ_pos d
  have h1 : 1 - 2 * ε ≤ (m : ℝ) * ρ⁻¹ ^ d := le_trans hgap hadv'
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt hρd_pos)
  rw [mul_assoc, inv_pow, inv_mul_cancel₀ (ne_of_gt hρd_pos), mul_one] at h2
  exact h2

/-! ### 5. Concrete non-vacuity witness (depth-2 3-bit majority tree on `Fin 9`, `ρ = 3 / 2`) -/

/-- Depth-2, width-3 visible majority tree whose 9 leaves have pairwise distinct queries in `Fin 9`. -/
def maj3VisibleTree2 : VisibleTree (Fin 9) 3 2 :=
  .node maj3 fun i =>
    .node maj3 fun j =>
      .leaf (leafEquivStep 3 1 (leafEquivStep 3 0 (⟨0, by simp⟩, j), i))

lemma maj3VisibleTree2_leafQuery_eq (ℓ : Fin (3 ^ 2)) :
    maj3VisibleTree2.leafQuery ℓ = ℓ := by
  simp only [maj3VisibleTree2, VisibleTree.leafQuery]
  have h0 : (⟨0, by simp⟩ : Fin (3 ^ 0)) =
      ((leafEquivStep 3 0).symm ((leafEquivStep 3 1).symm ℓ).1).1 := by
    apply Fin.ext
    have hlt := ((leafEquivStep 3 0).symm ((leafEquivStep 3 1).symm ℓ).1).1.isLt
    omega
  rw [h0, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

lemma maj3VisibleTree2_leafQuery_injective : Function.Injective maj3VisibleTree2.leafQuery := by
  intro a b h
  simpa [maj3VisibleTree2_leafQuery_eq] using h

lemma maj3VisibleTree2_localFBS :
    maj3VisibleTree2.LocalFBSAtLeast (fun _ : Fin 9 => true) (3 / 2) := by
  refine ⟨?_, fun i => ⟨?_, fun j => trivial⟩⟩
  · have hchild : (fun i : Fin 3 =>
        (VisibleTree.node maj3 fun j : Fin 3 =>
          VisibleTree.leaf (leafEquivStep 3 1 (leafEquivStep 3 0 (⟨0, by simp⟩, j), i))).eval
          (fun _ : Fin 9 => true)) = fun _ => true := by
      ext i; simp [VisibleTree.eval, maj3]
    rw [hchild, fbsPrimal_maj3_allTrue]
  · change (3 / 2 : ℝ) ≤ fbsPrimal maj3 (fun _ => true)
    rw [fbsPrimal_maj3_allTrue]

/-- Non-vacuity witness for Lemma 5.4: the 9-leaf depth-2 majority tree has `fbs ≥ 9 / 4`. -/
theorem witness_fbs_composition_maj3_depth2 :
    (9 / 4 : ℝ) ≤ fbsPrimal maj3VisibleTree2.collapsedFn
      (fun ℓ => (fun _ : Fin 9 => true) (maj3VisibleTree2.leafQuery ℓ)) := by
  have h := fbs_tree_composition_lower_bound (fun _ : Fin 9 => true) (ρ := (3 / 2 : ℝ))
    (by norm_num) maj3VisibleTree2 maj3VisibleTree2_localFBS
  have hval : (3 / 2 : ℝ) ^ 2 = 9 / 4 := by norm_num
  linarith

/-- Non-vacuity witness for Theorem 5.1: for every `m`-query adaptive checker on
    `maj3VisibleTree2`, some root-flipping oracle limits distinguishing advantage to `≤ min 1 (m * 4 / 9)`. -/
theorem witness_lower_bound_maj3_depth2 {m : ℕ} (V : RandChecker (Fin 9) m) :
    ∃ O_N : Fin 9 → Bool,
      maj3VisibleTree2.eval O_N ≠ maj3VisibleTree2.eval (fun _ => true) ∧
      |V.acceptProb (fun _ => true) - V.acceptProb O_N| ≤ min 1 ((m : ℝ) * (4 / 9)) := by
  obtain ⟨O_N, hflip, hadv⟩ :=
    fbs_debate_lower_bound maj3VisibleTree2 maj3VisibleTree2_leafQuery_injective
      (fun _ => true) (ρ := (3 / 2 : ℝ)) (by norm_num) maj3VisibleTree2_localFBS V
  have hval : ((3 / 2 : ℝ)⁻¹) ^ 2 = 4 / 9 := by norm_num
  rw [hval] at hadv
  exact ⟨O_N, hflip, hadv⟩


/-! ### 6. Explicit interactive Alice–checker protocol and its compilation -/

/-- A deterministic `m`-query *interactive* checker that may also talk to the prover Alice.
    Besides querying the oracle (`query`) and halting (`output`), it may send a message
    `c : Msg` to Alice (`send`) and branch on Alice's reply `r : Msg`. Talking costs no queries. -/
inductive DetInteractiveChecker (Q Msg : Type*) : ℕ → Type _
  | output {m : ℕ} (b : Bool) : DetInteractiveChecker Q Msg m
  | query {m : ℕ} (s : Q) (next : Bool → DetInteractiveChecker Q Msg m) :
      DetInteractiveChecker Q Msg (m + 1)
  | send {m : ℕ} (c : Msg) (next : Msg → DetInteractiveChecker Q Msg m) :
      DetInteractiveChecker Q Msg m

/-- The prover's messages are either checker-to-prover messages or prover replies. -/
abbrev PMsg (Msg : Type*) := Msg ⊕ Msg

/-- A deterministic prover (Alice) strategy for the interaction: Alice's reply is a function of the
    transcript of messages exchanged so far. Alice never sees the oracle `O` directly; she only sees
    what the checker tells her. (Oracle answers are not part of the transcript because Alice can
    simulate the checker's deterministic choices.) -/
abbrev ProverStrategy (Msg : Type*) := List (PMsg Msg) → Msg

/-- Run the interaction between `C` and prover `A` against oracle `O`, carrying the transcript. -/
def DetInteractiveChecker.runWith {Q Msg : Type*} (A : ProverStrategy Msg) :
    ∀ {m : ℕ}, DetInteractiveChecker Q Msg m → List (PMsg Msg) → (Q → Bool) → Bool
  | _, .output b, _, _ => b
  | _, .query s next, t, O => (next (O s)).runWith A t O
  | _, .send c next, t, O =>
      let r := A (t ++ [Sum.inl c])
      (next r).runWith A (t ++ [Sum.inl c, Sum.inr r]) O

/-- **Compilation.** Fixing the prover strategy `A`, an interactive checker compiles into an
    ordinary `DetChecker Q m`: every `send` node is replaced by the branch Alice actually takes. -/
def DetInteractiveChecker.compile {Q Msg : Type*} (A : ProverStrategy Msg) :
    ∀ {m : ℕ}, DetInteractiveChecker Q Msg m → List (PMsg Msg) → DetChecker Q m
  | _, .output b, _ => .output b
  | _, .query s next, t => .query s fun b => (next b).compile A t
  | _, .send c next, t =>
      let r := A (t ++ [Sum.inl c])
      (next r).compile A (t ++ [Sum.inl c, Sum.inr r])

/-- The compiled checker behaves exactly like the interaction, for every oracle. -/
theorem DetInteractiveChecker.compile_run {Q Msg : Type*} (A : ProverStrategy Msg) :
    ∀ {m : ℕ} (C : DetInteractiveChecker Q Msg m) (t : List (PMsg Msg)) (O : Q → Bool),
      (C.compile A t).run O = C.runWith A t O
  | _, .output _, _, _ => rfl
  | _, .query s next, t, O => by
      simp only [DetInteractiveChecker.compile, DetChecker.run, DetInteractiveChecker.runWith]
      exact (next (O s)).compile_run A t O
  | _, .send c next, t, O => by
      simp only [DetInteractiveChecker.compile, DetInteractiveChecker.runWith]
      exact (next (A (t ++ [Sum.inl c]))).compile_run A _ O

/-- A randomized `m`-query interactive checker: a finite distribution over deterministic
    interactive checkers (the checker's random tape; a randomized prover with a finite tape can be
    absorbed into the same index). -/
structure RandInteractiveChecker (Q Msg : Type*) (m : ℕ) where
  ι : Type
  [fintype : Fintype ι]
  prob : ι → ℝ
  prob_nonneg : ∀ r : ι, 0 ≤ prob r
  prob_sum : ∑ r : ι, prob r = 1
  det : ι → DetInteractiveChecker Q Msg m

attribute [instance] RandInteractiveChecker.fintype

/-- Acceptance probability of the interactive checker `V` talking to prover `A`, under `O`. -/
def RandInteractiveChecker.acceptProb {Q Msg : Type*} {m : ℕ}
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg) (O : Q → Bool) : ℝ :=
  ∑ r : V.ι, if (V.det r).runWith A [] O = true then V.prob r else 0

/-- Compile a randomized interactive checker plus prover into a `RandChecker Q m`. -/
def RandInteractiveChecker.compile {Q Msg : Type*} {m : ℕ}
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg) : RandChecker Q m where
  ι := V.ι
  prob := V.prob
  prob_nonneg := V.prob_nonneg
  prob_sum := V.prob_sum
  det := fun r => (V.det r).compile A []

/-- **Reduction lemma.** The compiled `RandChecker` has exactly the same acceptance
    probability as the interactive protocol, for every oracle `O`. -/
theorem RandInteractiveChecker.compile_acceptProb {Q Msg : Type*} {m : ℕ}
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg) (O : Q → Bool) :
    (V.compile A).acceptProb O = V.acceptProb A O := by
  simp only [RandChecker.acceptProb, RandInteractiveChecker.acceptProb, RandInteractiveChecker.compile]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [DetInteractiveChecker.compile_run]

/-- Probability that the interactive checker outputs the correct root value under `O`. -/
def RandInteractiveChecker.correctProb {Q Msg : Type*} {q d m : ℕ}
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg)
    (T : VisibleTree Q q d) (O : Q → Bool) : ℝ :=
  ∑ r : V.ι, if (V.det r).runWith A [] O = T.eval O then V.prob r else 0

/-- **Theorem 5.1 for interactive checkers.** With any fixed prover strategy `A`, for every
    randomized `m`-query interactive checker `V` there is an oracle `O_N` flipping the root value
    whose distinguishing advantage is at most `min 1 (m · ρ⁻ᵈ)`. -/
theorem fbs_debate_interactive_lower_bound {Q Msg : Type*} [DecidableEq Q] {q d m : ℕ}
    (T : VisibleTree Q q d) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hlocal : T.LocalFBSAtLeast O_Y ρ)
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg) :
    ∃ O_N : Q → Bool,
      T.eval O_N ≠ T.eval O_Y ∧
      |V.acceptProb A O_Y - V.acceptProb A O_N| ≤ min 1 ((m : ℝ) * ρ⁻¹ ^ d) := by
  obtain ⟨O_N, hflip, hadv⟩ := fbs_debate_lower_bound T hinj O_Y hρ hlocal (V.compile A)
  rw [V.compile_acceptProb, V.compile_acceptProb] at hadv
  exact ⟨O_N, hflip, hadv⟩

/-- **Query-complexity corollary for interactive checkers.** -/
theorem fbs_debate_interactive_query_lower_bound {Q Msg : Type*} [DecidableEq Q] {q d m : ℕ}
    (T : VisibleTree Q q d) (hinj : Function.Injective T.leafQuery)
    (O_Y : Q → Bool) {ρ ε : ℝ} (hρ : 1 ≤ ρ)
    (hlocal : T.LocalFBSAtLeast O_Y ρ)
    (V : RandInteractiveChecker Q Msg m) (A : ProverStrategy Msg)
    (hacc : ∀ O : Q → Bool, 1 - ε ≤ V.correctProb A T O) :
    (1 - 2 * ε) * ρ ^ d ≤ (m : ℝ) := by
  refine fbs_debate_query_lower_bound T hinj O_Y hρ hlocal (V.compile A) fun O => ?_
  have h := hacc O
  simp only [RandInteractiveChecker.correctProb] at h
  simp only [RandInteractiveChecker.compile]
  refine le_trans h (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
  simp only [DetInteractiveChecker.compile_run]

/-- Non-vacuity: Theorem 5.1 for interactive checkers on the 9-leaf majority tree. -/
theorem witness_interactive_lower_bound_maj3_depth2 {Msg : Type*} {m : ℕ}
    (V : RandInteractiveChecker (Fin 9) Msg m) (A : ProverStrategy Msg) :
    ∃ O_N : Fin 9 → Bool,
      maj3VisibleTree2.eval O_N ≠ maj3VisibleTree2.eval (fun _ => true) ∧
      |V.acceptProb A (fun _ => true) - V.acceptProb A O_N| ≤ min 1 ((m : ℝ) * (4 / 9)) := by
  obtain ⟨O_N, hflip, hadv⟩ :=
    fbs_debate_interactive_lower_bound maj3VisibleTree2 maj3VisibleTree2_leafQuery_injective
      (fun _ => true) (ρ := (3 / 2 : ℝ)) (by norm_num) maj3VisibleTree2_localFBS V A
  have hval : ((3 / 2 : ℝ)⁻¹) ^ 2 = 4 / 9 := by norm_num
  rw [hval] at hadv
  exact ⟨O_N, hflip, hadv⟩

end SensitiveDebate.FBSDebate
