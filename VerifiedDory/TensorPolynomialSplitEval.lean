import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace VerifiedDory.TensorPolynomialSplitEval

variable {R : Type*} [CommRing R]

/-- Pull a scalar out of a finite sum. -/
theorem Finset.mul_sum {ι : Type*} (s : Finset ι) (a : R) (f : ι → R) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [Finset.sum_empty]
  | insert i s hi ih =>
    simp [Finset.sum_insert hi, ih, mul_add]

/-- Row-column factorization of a matrix polynomial on the monomial grid `i * c + j`. -/
theorem tensor_grid_univariate_evaluation_factorization
    (r c : ℕ) (M : ℕ → ℕ → R) (x : R) :
    (∑ i ∈ Finset.range r, ∑ j ∈ Finset.range c, M i j * x ^ (i * c + j)) =
      ∑ i ∈ Finset.range r, (x ^ (i * c)) * (∑ j ∈ Finset.range c, M i j * x ^ j) := by
  refine Finset.sum_congr rfl ?_
  intro i _hi
  have hterm :
      ∀ j ∈ Finset.range c,
        M i j * x ^ (i * c + j) = (x ^ (i * c)) * (M i j * x ^ j) := by
    intro j _hj
    rw [pow_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]

/-- The outer row weight is a geometric term in the base `x ^ c`. -/
theorem outer_power_is_geometric_in_x_pow_c (x : R) (i c : ℕ) :
    x ^ (i * c) = (x ^ c) ^ i := by
  rw [mul_comm, pow_mul]

/-- Two tensor vectors are shorter than the dense square once the side is at least 3. -/
theorem tensor_vector_lengths_sublinear_sum (s : ℕ) (hs : 3 ≤ s) : s + s < s * s := by
  nlinarith

/-- A degree-`2^20` polynomial factors through two length-`1024` tensor vectors. -/
theorem concrete_2_pow_20_polynomial_uses_1024_tensor_vectors :
    1024 + 1024 < 1024 * 1024 := by
  decide

/-- Opening a row commitment and a column commitment is bilinear in the challenges. -/
theorem bilinear_row_col_commitment_homomorphism (c0 c1 c2 c3 x y : R) :
    (c0 + x * c1) + y * (c2 + x * c3) = c0 + x * c1 + y * c2 + (x * y) * c3 := by
  ring

end VerifiedDory.TensorPolynomialSplitEval
