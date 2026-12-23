# Sensitive Debate in Lean 4

A Lean 4 formalization of the core theorems of

> Jiawei Li, Zhiyang Xun, Lijie Chen, and Jonah Brown-Cohen.
> *How to Have a Sensitive Debate: An Instance-Optimal Protocol for AI Debate.*
> [arXiv:2610.02557](https://arxiv.org/abs/2610.02557) (v1, Oct 1, 2026); NeurIPS 2026 poster.

plus an extension to **non-uniform decomposition trees** with an adaptive-budget protocol whose
soundness matches the lower bound on every tree (Section "Non-uniform extension" below).

The development uses Lean `v4.37.0-rc2` and Mathlib pinned at
`af91b10639455980660a841248276e69b23846b7`. Every public theorem and lemma (108 declarations)
builds with no `sorry` and depends only on Lean's standard axioms `propext`,
`Classical.choice`, and `Quot.sound` (three use a subset; see [`axioms.txt`](axioms.txt)).

## What is formalized

**From the paper**

- Definitions 3.1–3.4: one-step aggregators, decomposition trees, primal and dual fractional
  block sensitivity (FBS).
- LP strong duality for FBS and the sampling lemma used by the protocol, proved from Mathlib's
  geometric Hahn–Banach separation theorem.
- The recursive FBS debate protocol, with the exact probability that Alice loses.
- **Theorem 4.1 (Completeness)**: an honest Alice following a decomposition tree whose internal
  nodes satisfy the FBS bound never loses. (The paper's running-time and query-count claims in
  Theorem 4.1 are not formalized.)
- **Theorem 4.2 (Soundness)**: if Alice's top-level claim is wrong, she loses with probability at
  least `ρ⁻ᵈ`, for every deterministic adaptive strategy and every finite mixed strategy.
- **Lemma 5.2** (a light sensitive block), **Lemma 5.4** (depth composition), **Theorem 5.3**
  (collapsed-function lower bound), **Theorem 5.1** (adaptive-checker lower bound), and the
  query-complexity corollary `(1 − 2ε) ρᵈ ≤ m`.
- An explicit interactive Alice–checker model (the checker may query the oracle or exchange
  messages with Alice) and a compilation of it into ordinary `m`-query decision trees that
  preserves acceptance probability. Theorem 5.1 and its corollary are deduced for this model.

**Non-uniform extension**

The paper's bounds use one uniform bound `ρ` and one depth `d`. Here decomposition trees may have
arbitrary shape: per-node width, per-node aggregator, and per-branch depth. A recursive
tree sensitivity `Λ(T)` is defined by `Λ(leaf) = 1` and
`Λ(node φ children) = wfbs(φ, z; weights Λ(children))`, where `wfbs` is weighted fractional
block sensitivity.

- An **adaptive-budget protocol**: at each node Alice declares a positive budget `w i ≥ 1` for
  each child along with the child answers; Bob checks `wfbs(f, z; w) ≤ B` and samples child `i`
  with probability proportional to `w i · t i` from an optimal weighted dual solution `t`.
  The child budget becomes the budget for the next level.
- Soundness: a wrong root claim loses with probability at least `B⁻¹` (deterministic and mixed
  strategies). Completeness: the honest strategy declaring subtree sensitivities wins with
  probability 1 whenever the root budget is at least `Λ(T)`.
- Lower bound: for every distinct-leaf tree, every `m`-query checker (including interactive
  ones) has distinguishing advantage at most `min(1, m / Λ(T))`, and a checker that is correct
  with probability `1 − ε` on every oracle needs `(1 − 2ε) Λ(T) ≤ m`.
- The composition lemma `Λ(T) ≤ fbs(F_T)` connects the two, so upper and lower bounds match at
  `Λ(T)` on every such tree. On uniform trees `Λ(T) ≤ ρᵈ`, which recovers Theorems 4.2 and 5.1.
- Separation witness: the 4-leaf tree `and2(maj3, id1)` has `Λ = 5/2 < 4 = ρ_max²`, so the
  non-uniform bound is strictly stronger than the uniform one on this tree.

## Verification table

Line numbers refer to the files in this repository.

| Result | File | Lean declaration | Line |
|---|---|---|---|
| Def. 3.1 one-step aggregator | `SensitiveDebate/FBSDebate.lean` | `OneStepAggregator` | 536 |
| Def. 3.2 decomposition tree | `SensitiveDebate/FBSDebate.lean` | `DecompositionTree` | 542 |
| Def. 3.3 primal FBS | `SensitiveDebate/FBSDebate.lean` | `fbsPrimal` | 104 |
| Def. 3.4 dual FBS | `SensitiveDebate/FBSDebate.lean` | `fbsDual` | 108 |
| FBS weak duality | `SensitiveDebate/FBSDebate.lean` | `fbsPrimal_le_fbsDual` | 204 |
| Dual optimum attained | `SensitiveDebate/FBSDebate.lean` | `exists_optimal_dual` | 492 |
| FBS strong duality | `SensitiveDebate/FBSDebate.lean` | `fbs_strong_duality` | 509 |
| Sampling lemma | `SensitiveDebate/FBSDebate.lean` | `sampling_lemma` | 520 |
| **Thm 4.2** soundness (deterministic adaptive Alice) | `SensitiveDebate/FBSDebate.lean` | `fbs_debate_soundness` | 696 |
| Thm 4.2 soundness (finite mixed Alice) | `SensitiveDebate/FBSDebate.lean` | `fbs_debate_soundness_mixed` | 949 |
| **Thm 4.1** completeness (zero loss for honest strategy) | `SensitiveDebate/FBSDebate.lean` | `fbs_debate_completeness` | 757 |
| Witness: `fbs(MAJ₃, 111) = 3/2` | `SensitiveDebate/FBSDebate.lean` | `fbsPrimal_maj3_allTrue` | 779 |
| Witness: depth-2 majority, soundness `4/9` | `SensitiveDebate/FBSDebate.lean` | `witness_soundness_depth2` | 903 |
| Witness: depth-2 majority, completeness | `SensitiveDebate/FBSDebate.lean` | `witness_completeness_depth2` | 918 |
| Witness: depth-2 majority, mixed soundness `4/9` | `SensitiveDebate/FBSDebate.lean` | `witness_soundness_mixed_depth2` | 963 |
| **Lemma 5.2** light sensitive block | `SensitiveDebate/FBSLowerBound.lean` | `exists_light_sensitive_block` | 57 |
| **Lemma 5.4** depth composition | `SensitiveDebate/FBSLowerBound.lean` | `fbs_tree_composition_lower_bound` | 321 |
| **Thm 5.3** collapsed-function lower bound | `SensitiveDebate/FBSLowerBound.lean` | `collapsed_function_lower_bound` | 532 |
| **Thm 5.1** adaptive-checker lower bound | `SensitiveDebate/FBSLowerBound.lean` | `fbs_debate_lower_bound` | 618 |
| Query-complexity corollary of Thm 5.1 | `SensitiveDebate/FBSLowerBound.lean` | `fbs_debate_query_lower_bound` | 643 |
| Witness: Lemma 5.4 on depth-2 majority (`9/4`) | `SensitiveDebate/FBSLowerBound.lean` | `witness_fbs_composition_maj3_depth2` | 725 |
| Witness: Thm 5.1 on depth-2 majority | `SensitiveDebate/FBSLowerBound.lean` | `witness_lower_bound_maj3_depth2` | 735 |
| Interactive checker model | `SensitiveDebate/FBSLowerBound.lean` | `DetInteractiveChecker`, `RandInteractiveChecker` | 752, 802 |
| Compilation preserves behavior | `SensitiveDebate/FBSLowerBound.lean` | `DetInteractiveChecker.compile_run` | 788 |
| Compilation preserves acceptance probability | `SensitiveDebate/FBSLowerBound.lean` | `RandInteractiveChecker.compile_acceptProb` | 828 |
| Thm 5.1 for interactive checkers | `SensitiveDebate/FBSLowerBound.lean` | `fbs_debate_interactive_lower_bound` | 844 |
| Query corollary for interactive checkers | `SensitiveDebate/FBSLowerBound.lean` | `fbs_debate_interactive_query_lower_bound` | 857 |
| Witness: interactive Thm 5.1 on depth-2 majority | `SensitiveDebate/FBSLowerBound.lean` | `witness_interactive_lower_bound_maj3_depth2` | 872 |
| Recursive tree sensitivity `Λ(T)` | `SensitiveDebate/FBSNonUniform.lean` | `NonUniformTree.treeSensitivity` | 773 |
| Weighted FBS strong duality | `SensitiveDebate/FBSNonUniform.lean` | `weightedFbs_strong_duality` | 478 |
| Weighted sampling distribution | `SensitiveDebate/FBSNonUniform.lean` | `exists_weighted_sampling_dist` | 258 |
| Adaptive-budget soundness | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_fbs_soundness` | 634 |
| Adaptive-budget soundness (mixed) | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_fbs_soundness_mixed` | 703 |
| Adaptive-budget completeness at `B ≥ Λ(T)` | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_fbs_completeness` | 843 |
| Uniform recovery `Λ(T) ≤ ρᵈ` | `SensitiveDebate/FBSNonUniform.lean` | `treeSensitivity_le_pow_of_uniform` | 887 |
| Composition `Λ(T) ≤ fbs(F_T)` | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_tree_composition_lower_bound` | 1069 |
| Non-uniform lower bound (checkers) | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_fbs_lower_bound` | 1179 |
| Non-uniform lower bound (interactive) | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_fbs_interactive_lower_bound` | 1256 |
| Non-uniform query corollary (interactive) | `SensitiveDebate/FBSNonUniform.lean` | `nonUniform_fbs_interactive_query_lower_bound` | 1270 |
| Witness: `Λ(asymTree) = 5/2` | `SensitiveDebate/FBSNonUniform.lean` | `asymTree_sensitivity_eq` | 1425 |
| Witness: `5/2 < 4` separation | `SensitiveDebate/FBSNonUniform.lean` | `asymTree_strict_separation` | 1449 |
| Witness: matching interactive bound `min(1, 2m/5)` | `SensitiveDebate/FBSNonUniform.lean` | `witness_asymTree_interactive_lower_bound` | 1462 |

## Findings during formalization

1. **Theorem 4.2 omits `1 ≤ ρ`.** As stated, Theorem 4.2 assumes only `A(x) ≠ L(x)`. If
   `0 < ρ < 1` and `d ≥ 1`, then `ρ⁻ᵈ > 1`, which cannot lower-bound a probability. The
   formalization assumes `1 ≤ ρ`. The gap is in the statement only: when Alice loses immediately at a node, the loss
   probability is 1, and `1 ≥ 1/ρ` holds only if `1 ≤ ρ`. Theorems 5.1 and
   Lemma 5.4 do state `ρ ≥ 1`.
2. **Step 3 is undefined when there are no sensitive blocks.** Step 3 sets
   `pᵢ = tᵢ / ∑ⱼ tⱼ`. If the local function has no sensitive block at `z`, the optimal dual
   value can be `0`, giving `0/0`. The formalization uses a uniform fallback distribution in
   that case (`bobDist`). Neither theorem depends on which distribution is used there. In
   Theorem 4.2, whenever the current claim is wrong and both checks pass, the set of children
   Alice answered incorrectly is a sensitive block, so the fallback is never reached. In
   Theorem 4.1 the honest strategy loses with probability 0 whichever child Bob samples.
3. **Lemma 5.2 and primal attainment.** The paper's proof of Lemma 5.2 samples a sensitive block
   from "an optimal primal solution". Existence of an optimal primal solution is not proved in
   the paper. The formalization avoids it: it picks a sensitive block of minimum `p`-mass and
   uses near-optimal feasible primal solutions (`exists_light_sensitive_block`). Separately,
   FBS strong duality and dual attainment are proved directly from Mathlib's
   `geometric_hahn_banach_compact_closed`, with no external LP library.

## Prior art, scope, and limitations

**Prior art**

- Composition of fractional block sensitivity / fractional certificate complexity for Boolean
  functions on disjoint inputs is known: Avishay Tal, *Properties and applications of Boolean
  function composition*, ECCC TR12-163 (2012) and ITCS 2013; Justin Gilmer, Michael Saks, and
  Srikanth Srinivasan, *Composition limits and separating examples for some Boolean function
  complexity measures*, Combinatorica 36(3), 2016, [arXiv:1306.0630](https://arxiv.org/abs/1306.0630).
  The paper itself notes (remark after Theorem 5.1) that GSS recover the `Ω(ρᵈ)` randomized-query
  lower bound for independent leaves. The weighted composition behind `Λ(T)` is in this line of
  work; we have not checked whether the exact recursive identity `Λ(T)` appears explicitly in it.
  What is new here is the adaptive-budget debate protocol and the matching protocol/checker bounds
  stated in terms of `Λ(T)`.
- [kpcpark/fault-tolerant-oversight](https://github.com/kpcpark/fault-tolerant-oversight)
  formalizes FBS duality in the one-step, `k = 0` case (its "Foundation": exact recovery of
  Definitions 3.3–3.4 of arXiv:2610.02557 at zero blind spots), as part of a study of oversight
  with persistent blind spots. As far as we checked, it does not formalize the recursive debate
  protocol, Theorems 4.1, 4.2, 5.1, 5.3, or Lemmas 5.2 and 5.4; its README lists recursive
  depth-`d` composition under blind spots as an open boundary. This repository adds the
  recursive protocol and those theorems, the interactive-checker compilation, and the non-uniform
  extension. No code from that repository is used here.

**Not formalized**

- Running time `O(d(T_D + qT))` and query count `O(dqQ)` in Theorem 4.1.
- Repetition amplification (`O(ρᵈ log n)` repetitions for error `1/poly(n)`).
- The dominant-strategy equilibrium claims of the paper.
- Computability: Bob's distribution is defined with `Classical.choose` on an optimal dual
  solution; no executable LP solver is provided.
- The reverse inequality `fbs(F_T) ≤ Λ(T)`. Only `Λ(T) ≤ fbs(F_T)` is proved. This is enough
  for the matching upper and lower bounds above, because the lower bound is stated in terms of
  `Λ(T)` and the composition lemma only makes the collapsed-function bound stronger.

**Modeling caveats**

- In the interactive model, Alice's strategy is a deterministic function of the transcript of
  messages exchanged with the checker. Oracle answers are not included in that transcript, and
  the checker's randomness is a finite distribution over deterministic interactive checkers.
- `AllSensitive` requires every internal node to have at least one sensitive block at the
  induced child values. Trees with locally constant subtrees (`Λ = 0`) are excluded from the
  non-uniform completeness and lower-bound statements.
- Lower bounds assume pairwise distinct leaf queries, as in the paper. Shared leaves (DAG
  decompositions) are not treated.
- Everything is finite and discrete: Boolean functions on `Fin q → Bool`, finite distributions.

**Scope of the claims.** This repository proves mathematical statements inside the paper's model.
Irving and Brewer, [*Obstacles to Scalable Oversight*](https://resolution.org/post/obstacles-to-scalable-oversight)
(Dec 2026), argue that stability-based debate, including this paper's refinement, may not scale
beyond roughly MA and may be a dead end. Nothing here addresses that critique or claims that the
protocol is scalable in practice.

## Build and verify

```bash
lake exe cache get
lake build
lake env lean AxiomCheck.lean
grep -rnwE "sorry|admit" --include='*.lean' SensitiveDebate/ SensitiveDebate.lean | grep -v '`'   # prints nothing
```

`AxiomCheck.lean` prints the axioms of all 108 public theorems and lemmas. The checked output is
saved in [`axioms.txt`](axioms.txt). CI runs the same steps.

## Layout

- `SensitiveDebate/FBSDebate.lean`: definitions, duality, protocol, Theorems 4.1 and 4.2, mixed strategies.
- `SensitiveDebate/FBSLowerBound.lean`: Section 5 lower bounds and the interactive-checker model.
- `SensitiveDebate/FBSNonUniform.lean`: non-uniform trees, `Λ(T)`, adaptive-budget protocol, separation witness.

## License

Apache-2.0. See [LICENSE](LICENSE).
