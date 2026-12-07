import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace VerifiedDory.DorySoundnessExtractor

/-- Three pairwise-distinct challenges pin a degree-2 Laurent transcript. -/
theorem three_distinct_challenges_uniquely_extract_laurent_inner_product
    (dm1 d0 d1 dm1' d0' d1' a1 a2 a3 : ℤ)
    (h12 : a1 ≠ a2) (h23 : a2 ≠ a3) (h13 : a1 ≠ a3)
    (e1 : dm1 + d0 * a1 + d1 * a1 ^ 2 = dm1' + d0' * a1 + d1' * a1 ^ 2)
    (e2 : dm1 + d0 * a2 + d1 * a2 ^ 2 = dm1' + d0' * a2 + d1' * a2 ^ 2)
    (e3 : dm1 + d0 * a3 + d1 * a3 ^ 2 = dm1' + d0' * a3 + d1' * a3 ^ 2) :
    d1 = d1' ∧ d0 = d0' ∧ dm1 = dm1' := by
  have z1 : (dm1 - dm1') + (d0 - d0') * a1 + (d1 - d1') * a1 ^ 2 = 0 := by
    have hdiff :
        (dm1 - dm1') + (d0 - d0') * a1 + (d1 - d1') * a1 ^ 2 =
          (dm1 + d0 * a1 + d1 * a1 ^ 2) - (dm1' + d0' * a1 + d1' * a1 ^ 2) := by
      ring
    rw [hdiff, e1]
    ring
  have z2 : (dm1 - dm1') + (d0 - d0') * a2 + (d1 - d1') * a2 ^ 2 = 0 := by
    have hdiff :
        (dm1 - dm1') + (d0 - d0') * a2 + (d1 - d1') * a2 ^ 2 =
          (dm1 + d0 * a2 + d1 * a2 ^ 2) - (dm1' + d0' * a2 + d1' * a2 ^ 2) := by
      ring
    rw [hdiff, e2]
    ring
  have z3 : (dm1 - dm1') + (d0 - d0') * a3 + (d1 - d1') * a3 ^ 2 = 0 := by
    have hdiff :
        (dm1 - dm1') + (d0 - d0') * a3 + (d1 - d1') * a3 ^ 2 =
          (dm1 + d0 * a3 + d1 * a3 ^ 2) - (dm1' + d0' * a3 + d1' * a3 ^ 2) := by
      ring
    rw [hdiff, e3]
    ring
  have sub12 :
      (d0 - d0') * (a1 - a2) + (d1 - d1') * (a1 ^ 2 - a2 ^ 2) = 0 := by
    have hdiff :
        ((dm1 - dm1') + (d0 - d0') * a1 + (d1 - d1') * a1 ^ 2) -
          ((dm1 - dm1') + (d0 - d0') * a2 + (d1 - d1') * a2 ^ 2) = 0 := by
      rw [z1, z2]
      ring
    have hfac :
        ((dm1 - dm1') + (d0 - d0') * a1 + (d1 - d1') * a1 ^ 2) -
          ((dm1 - dm1') + (d0 - d0') * a2 + (d1 - d1') * a2 ^ 2) =
          (d0 - d0') * (a1 - a2) + (d1 - d1') * (a1 ^ 2 - a2 ^ 2) := by
      ring
    rw [← hfac]
    exact hdiff
  have fact12 :
      ((d0 - d0') + (d1 - d1') * (a1 + a2)) * (a1 - a2) = 0 := by
    have hfac :
        (d0 - d0') * (a1 - a2) + (d1 - d1') * (a1 ^ 2 - a2 ^ 2) =
          ((d0 - d0') + (d1 - d1') * (a1 + a2)) * (a1 - a2) := by
      ring
    rw [← hfac]
    exact sub12
  have s12 : (d0 - d0') + (d1 - d1') * (a1 + a2) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h12)
    rw [fact12, zero_mul]
  have sub23 :
      (d0 - d0') * (a2 - a3) + (d1 - d1') * (a2 ^ 2 - a3 ^ 2) = 0 := by
    have hdiff :
        ((dm1 - dm1') + (d0 - d0') * a2 + (d1 - d1') * a2 ^ 2) -
          ((dm1 - dm1') + (d0 - d0') * a3 + (d1 - d1') * a3 ^ 2) = 0 := by
      rw [z2, z3]
      ring
    have hfac :
        ((dm1 - dm1') + (d0 - d0') * a2 + (d1 - d1') * a2 ^ 2) -
          ((dm1 - dm1') + (d0 - d0') * a3 + (d1 - d1') * a3 ^ 2) =
          (d0 - d0') * (a2 - a3) + (d1 - d1') * (a2 ^ 2 - a3 ^ 2) := by
      ring
    rw [← hfac]
    exact hdiff
  have fact23 :
      ((d0 - d0') + (d1 - d1') * (a2 + a3)) * (a2 - a3) = 0 := by
    have hfac :
        (d0 - d0') * (a2 - a3) + (d1 - d1') * (a2 ^ 2 - a3 ^ 2) =
          ((d0 - d0') + (d1 - d1') * (a2 + a3)) * (a2 - a3) := by
      ring
    rw [← hfac]
    exact sub23
  have s23 : (d0 - d0') + (d1 - d1') * (a2 + a3) = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h23)
    rw [fact23, zero_mul]
  have hd1mul : (d1 - d1') * (a1 - a3) = 0 := by
    have hdiff :
        ((d0 - d0') + (d1 - d1') * (a1 + a2)) -
          ((d0 - d0') + (d1 - d1') * (a2 + a3)) = 0 := by
      rw [s12, s23]
      ring
    have hfac :
        ((d0 - d0') + (d1 - d1') * (a1 + a2)) -
          ((d0 - d0') + (d1 - d1') * (a2 + a3)) =
          (d1 - d1') * (a1 - a3) := by
      ring
    rw [← hfac]
    exact hdiff
  have hd1z : d1 - d1' = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr h13)
    rw [hd1mul, zero_mul]
  have hd1 : d1 = d1' := sub_eq_zero.mp hd1z
  have hd0z : d0 - d0' = 0 := by
    have h := s12
    rw [hd1z] at h
    simpa using h
  have hd0 : d0 = d0' := sub_eq_zero.mp hd0z
  have hdmz : dm1 - dm1' = 0 := by
    have h := z1
    rw [hd0z, hd1z] at h
    simpa using h
  exact ⟨hd1, hd0, sub_eq_zero.mp hdmz⟩

/-- A single known challenge lets a cheating prover swap the claimed inner product. -/
theorem predictable_single_challenge_allows_false_inner_product_forgery :
    (100 : ℤ) ≠ 10 ∧
      (-180) + 100 * 2 + 0 * 4 = 0 + 10 * 2 + 0 * 4 := by
  decide

/-- Two distinct challenges do not pin a degree-2 Laurent transcript. -/
theorem two_challenges_insufficient_for_laurent_degree_two_extraction :
    (1 : ℤ) ≠ 2 ∧ (13 : ℤ) ≠ 10 ∧
      (-2 + 13 * 1 + (-1) * 1 = 10) ∧
      (-2 + 13 * 2 + (-1) * 4 = 20) := by
  decide

/-- A zero challenge is not a unit, so the Laurent denominator step excludes it. -/
theorem zero_challenge_excluded_for_invertibility (α_inv : ℤ) :
    (0 : ℤ) * α_inv ≠ 1 := by
  simp

end VerifiedDory.DorySoundnessExtractor
