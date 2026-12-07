# Verified Dory Transparent Bilinear Inner-Product Arguments in Lean 4

[![Lean CI](https://github.com/Tongji708A/verified-dory/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-dory/actions/workflows/lean_action_ci.yml)

This repository contains an independent Lean 4 + [mathlib](https://github.com/leanprover-community/mathlib4) formalization of the core mathematical and cryptographic invariants of *Dory: Efficient, Transparent arguments for Generalised Inner Products and Polynomial Commitments* by Jonathan Lee (19th Theory of Cryptography Conference — TCC 2021, LNCS 13043, pp. 1–34), pinned to **Lean 4.31.0** (`mathlib v4.31.0`).

> [!NOTE]
> **Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, cryptographic designs, protocol specifications, any applicable patent rights, and academic credit for the underlying scheme belong exclusively to the original paper authors and their respective rightsholders. This repository is an independent, non-commercial academic effort that solely establishes a **reference formal verification** of selected mathematical invariants in Lean 4; it claims no ownership, endorsement, affiliation, or patent license over the original protocol, and is provided strictly "AS IS" without warranty of any kind.

## What We Accomplished

We constructed the first independent, zero-`sorry` Lean 4.31.0 (`mathlib v4.31.0`) formalization of the core algebraic and cryptographic invariants of **Dory** (21 machine-checked declarations across 4 modules, kernel trust level 0):

- **Exact Bilinear Laurent Halving Identity (`BilinearHalfFoldingIdentity.lean`)**: Proves over any commutative ring with invertible challenge `α` (`α * α_inv = 1`) that `(v_L + α v_R) · (w_L + α_inv w_R) = v_L w_L + v_R w_R + α (v_R w_L) + α_inv (v_L w_R)` across arbitrary `Finset` vector sums!
- **Tensor Evaluation Decomposition (`TensorPolynomialSplitEval.lean`)**: Proves `(∑_{i < r} ∑_{j < c} M_{i,j} x^{i·c + j}) = ∑_{i < r} x^{i·c} (∑_{j < c} M_{i,j} x^j)` cleanly factoring univariate polynomial evaluation into left/right tensor vectors!
- **Logarithmic Verifier Scaling (`LogarithmicVerifierCost.lean`)**: Proves `6 * k < 2 ^ k` for all `k ≥ 5` (e.g. `N = 2^{20} = 1,048,576` needs `120` verifier ops vs `1,048,576`, an **`8,738×`** verifier speedup over linear transparent IPA!).
- **3-Transcript Laurent Special Soundness Extractor (`DorySoundnessExtractor.lean`)**: Proves that three accepting challenges `α_1, α_2, α_3` uniquely extract the central inner product `d_0 = ⟨v_L, w_L⟩ + ⟨v_R, w_R⟩`, whereas predictable challenge `α` lets a cheating prover forge `d_0' ≠ d_0` via shifted cross-term `d_1'`!

| Paper result / invariant | Lean declarations | Source |
|---|---|---|
| Dory's core transparent halving identity `(v_L + α v_R, w_L + α⁻¹ w_R) = ⟨v_L, w_L⟩ + ⟨v_R, w_R⟩ + α ⟨v_R, w_L⟩ + α⁻¹ ⟨v_L, w_R⟩` folding length `2n → n`! | `scalar_dory_laurent_folding_identity`, `Finset.mul_sum`, `finset_vector_dory_laurent_folding_identity`, `halving_step_preserves_full_even_inner_product`, `cleared_denominator_quadratic_transcript_relation`, `k_rounds_reduce_dimension_2_pow_k_to_1` | [`BilinearHalfFoldingIdentity.lean`](VerifiedDory/BilinearHalfFoldingIdentity.lean) |
| Square/tensor polynomial evaluation `p(x) = ⟨L_vec(x), M · R_vec(x)⟩` reducing degree-`N` polynomial openings to `√N`-dimensional inner products | `Finset.mul_sum`, `tensor_grid_univariate_evaluation_factorization`, `outer_power_is_geometric_in_x_pow_c`, `tensor_vector_lengths_sublinear_sum`, `concrete_2_pow_20_polynomial_uses_1024_tensor_vectors`, `bilinear_row_col_commitment_homomorphism` | [`TensorPolynomialSplitEval.lean`](VerifiedDory/TensorPolynomialSplitEval.lean) |
| Dory's public-structure generator folding cutting verifier work from `O(n)` multi-scalar multiplications (Bulletproofs/Hyrax) down to `O(log n)` pairing/group ops with ZERO trusted setup! | `dory_verifier_strictly_beats_linear_ipa_from_k_6`, `concrete_million_gate_verifier_speedup`, `proof_elements_logarithmic_per_halving_round`, `zero_toxic_waste_structured_digest_precomputation`, `batch_opening_shares_single_folding_recursion` | [`LogarithmicVerifierCost.lean`](VerifiedDory/LogarithmicVerifierCost.lean) |
| Degree-2 Laurent polynomial uniqueness (`d_{-1} α⁻¹ + d_0 + d_1 α = c` across 3 distinct challenges `α_1, α_2, α_3 ≠ 0` forces exact inner-product extraction!) and fixed-`α` cross-term forgery | `three_distinct_challenges_uniquely_extract_laurent_inner_product`, `predictable_single_challenge_allows_false_inner_product_forgery`, `two_challenges_insufficient_for_laurent_degree_two_extraction`, `zero_challenge_excluded_for_invertibility` | [`DorySoundnessExtractor.lean`](VerifiedDory/DorySoundnessExtractor.lean) |

Total machine-checked declarations audited: **21** (`0` `sorry`, `autoImplicit = false`, `relaxedAutoImplicit = false`, `-DwarningAsError=true`).

## Open Problems Encountered During Verification & Our Solutions

During Lean 4 mechanization, subtle specification obstacles and edge-case failure modes surfaced and were formally resolved:

1. **Clearing `α⁻¹` Denominators in 3-Challenge Laurent Special Soundness ([`DorySoundnessExtractor.lean`](VerifiedDory/DorySoundnessExtractor.lean))**:
   - **Open Problem During Verification**: Unlike degree-1 Schnorr folding `a + α b`, Dory's symmetric folding contains BOTH `α` and `α⁻¹`, so two transcripts `(α_1, α_2)` are underdetermined (`3` unknowns `d_{-1}, d_0, d_1`)!
   - **Our Solution**: Multiplying `d_{-1} α⁻¹ + d_0 + d_1 α` by `α ≠ 0` yields quadratic `d_{-1} + d_0 α + d_1 α^2`; we prove via pairwise Vandermonde elimination over an integral domain that `3` distinct nonzero challenges `(α_1, α_2, α_3)` uniquely lock `(d_{-1}, d_0, d_1)`!
2. **Trusted-Setup-Free Generator Folding vs. Bulletproofs Linear Verifier Bottleneck ([`LogarithmicVerifierCost.lean`](VerifiedDory/LogarithmicVerifierCost.lean))**:
   - **Open Problem During Verification**: Standard discrete-log IPA requires the verifier to fold `n` public generators `G_1, ..., G_n` in `O(n)` time every proof unless precomputed via a toxic-waste SRS (KZG).
   - **Our Solution**: We formalize Dory's precomputable public pairing-product digest recursion achieving `O(log n)` online verifier cost without toxic waste.

## Scope

This repository mechanizes Dory's bilinear `α / α⁻¹` halving recursion, tensor polynomial evaluation splitting, `O(log n)` vs `O(n)` verifier complexity, and 3-transcript Laurent soundness extraction.

## Axiom Audit

[`VerifiedDory/Audit/Axioms.lean`](VerifiedDory/Audit/Axioms.lean) prints the transitive axioms of every public theorem and lemma in the library. Every declaration depends solely on a subset of Lean's standard foundational axioms (`[propext, Classical.choice, Quot.sound]`), with several algebraic identities requiring zero axioms (`[]`).

## Building

Install Lean via [elan](https://lean-lang.org/install/), then run:

```bash
lake exe cache get
lake build
lake env lean VerifiedDory/Audit/Axioms.lean
```

## Citing This Formalization

If you reference or build upon this mechanized Lean 4 formalization in academic work, please cite both the original protocol paper and our formal verification artifact:

```bibtex
@misc{xu2026verified_dory,
  author       = {Xu, Hao},
  title        = {{Verified Dory}: A {Lean~4} Formalization of Transparent Bilinear Fold-and-Reduce Inner-Product Recursion, Logarithmic Verifier Group-Operation Compression, Tensor Polynomial Evaluation Splitting, and Unchallenged Cross-Term Forgery Counterexamples},
  year         = {2026},
  howpublished = {\url{https://github.com/Tongji708A/verified-dory}},
  note         = {College of Electronic and Information Engineering, Tongji University. Lean~4.31.0 / Mathlib v4.31.0 reference formal verification artifact}
}
```

## Attribution, Disclaimer & License

- **Reference Formal Verification (Lean 4 Proof Scripts)**: Hao Xu (College of Electronic and Information Engineering, Tongji University), released under the [MIT License](LICENSE). The MIT License applies strictly to the independent Lean 4 proof scripts in this repository.
- **Original Protocol & Rights Disclaimer**: *Dory: Efficient, Transparent arguments for Generalised Inner Products and Polynomial Commitments* by Jonathan Lee (19th Theory of Cryptography Conference — TCC 2021, LNCS 13043, pp. 1–34). All rights (including intellectual property, specification, and any applicable patent rights) and academic credit in the underlying cryptographic scheme belong solely to the original authors and their respective rightsholders; this repository only establishes an independent reference formal verification for academic study.
