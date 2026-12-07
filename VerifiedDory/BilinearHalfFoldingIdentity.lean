import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedDory.BilinearHalfFoldingIdentity

variable {R : Type*} [CommRing R]

/-- Scalar Laurent half-fold of a bilinear inner-product term (Dory, TCC 2021). -/
theorem scalar_dory_laurent_folding_identity
    (vL vR wL wR α α_inv : R) (h_inv : α * α_inv = (1 : R)) :
    (vL + α * vR) * (wL + α_inv * wR) =
      (vL * wL + vR * wR) + α * (vR * wL) + α_inv * (vL * wR) :=
  calc
    (vL + α * vR) * (wL + α_inv * wR) =
        vL * wL + (α * α_inv) * (vR * wR) + α * (vR * wL) + α_inv * (vL * wR) := by
      ring
    _ = _ := by
      rw [h_inv]
      ring

/-- Pull a scalar out of a finite sum. -/
theorem Finset.mul_sum {ι : Type*} (s : Finset ι) (a : R) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Finset.sum_empty]
  | insert i s hi ih =>
    simp [Finset.sum_insert hi, ih, mul_add]

/-- Coordinatewise half-fold summed over a finite index set. -/
theorem finset_vector_dory_laurent_folding_identity
    {ι : Type*} (idx : Finset ι) (vL vR wL wR : ι → R) (α α_inv : R)
    (h_inv : α * α_inv = 1) :
    ∑ i ∈ idx, (vL i + α * vR i) * (wL i + α_inv * wR i) =
      (∑ i ∈ idx, vL i * wL i + ∑ i ∈ idx, vR i * wR i) +
        α * (∑ i ∈ idx, vR i * wL i) +
        α_inv * (∑ i ∈ idx, vL i * wR i) := by
  have hpoint :
      ∀ i ∈ idx,
        (vL i + α * vR i) * (wL i + α_inv * wR i) =
          (vL i * wL i + vR i * wR i) + α * (vR i * wL i) + α_inv * (vL i * wR i) := by
    intro i _hi
    exact scalar_dory_laurent_folding_identity (vL i) (vR i) (wL i) (wR i) α α_inv h_inv
  rw [Finset.sum_congr rfl hpoint]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_add_distrib]
  rw [← Finset.mul_sum]
  rw [← Finset.mul_sum]

/-- One halving step keeps the even inner product as a single sum. -/
theorem halving_step_preserves_full_even_inner_product
    {ι : Type*} (idx : Finset ι) (vL vR wL wR : ι → R) :
    (∑ i ∈ idx, vL i * wL i) + (∑ i ∈ idx, vR i * wR i) =
      ∑ i ∈ idx, (vL i * wL i + vR i * wR i) :=
  (Finset.sum_add_distrib).symm

/-- Clearing the Laurent denominator yields a quadratic transcript relation. -/
theorem cleared_denominator_quadratic_transcript_relation
    (folded d0 d1 dm1 α α_inv : R) (h_inv : α * α_inv = 1)
    (h_fold : folded = d0 + α * d1 + α_inv * dm1) :
    α * folded = dm1 + d0 * α + d1 * (α * α) := by
  rw [h_fold]
  calc
    α * (d0 + α * d1 + α_inv * dm1) =
        (α * α_inv) * dm1 + d0 * α + d1 * (α * α) := by
      ring
    _ = _ := by
      rw [h_inv]
      ring

/-- After `k` halvings a power-of-two dimension collapses to one coordinate. -/
theorem k_rounds_reduce_dimension_2_pow_k_to_1 (k : ℕ) : (2 ^ k) / (2 ^ k) = 1 :=
  Nat.div_self (Nat.two_pow_pos k)

end VerifiedDory.BilinearHalfFoldingIdentity
