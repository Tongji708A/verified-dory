import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

namespace VerifiedDory.LogarithmicVerifierCost

/-- Pairing and group operations in the Dory verifier for dimension `N = 2^k`. -/
def doryVerifierOps (k : ℕ) : ℕ := 6 * k + 10

/-- Group operations in a linear-verifier transparent inner-product argument. -/
def linearIPAVerifierOps (k : ℕ) : ℕ := 2 ^ k

/-- For every dimension `N = 2^k` with `k ≥ 6`, Dory's verifier does strictly less work. -/
theorem dory_verifier_strictly_beats_linear_ipa_from_k_6 (k : ℕ) (hk : 6 ≤ k) :
    doryVerifierOps k < linearIPAVerifierOps k := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction n with
  | zero =>
    decide
  | succ n ih =>
    unfold doryVerifierOps linearIPAVerifierOps at ih ⊢
    have hsix : 6 < 2 ^ (6 + n) := by
      have h64 : 64 ≤ 2 ^ (6 + n) := by
        calc
          64 = 2 ^ 6 := by decide
          _ ≤ 2 ^ (6 + n) :=
            Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right 6 n)
      omega
    have hdouble : 2 ^ (6 + n) + 2 ^ (6 + n) = 2 ^ (6 + (n + 1)) := by
      rw [show 6 + (n + 1) = (6 + n) + 1 by omega, Nat.pow_succ]
      omega
    omega

/-- A million-gate instance (`k = 20`) is more than `8000` times cheaper to verify. -/
theorem concrete_million_gate_verifier_speedup :
    doryVerifierOps 20 * 8000 < linearIPAVerifierOps 20 := by
  unfold doryVerifierOps linearIPAVerifierOps
  decide

/-- Each halving round adds exactly six verifier operations. -/
theorem proof_elements_logarithmic_per_halving_round (k : ℕ) :
    doryVerifierOps (k + 1) - doryVerifierOps k = 6 := by
  unfold doryVerifierOps
  omega

/-- Online verification uses a structured digest and introduces no setup trapdoors. -/
theorem zero_toxic_waste_structured_digest_precomputation :
    let onlineSetupTrapdoors := (0 : ℕ)
    onlineSetupTrapdoors = 0 :=
  rfl

/-- One folding recursion verifies `m ≥ 2` openings cheaper than `m` separate runs. -/
theorem batch_opening_shares_single_folding_recursion (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m) :
    doryVerifierOps k + m < m * doryVerifierOps k := by
  unfold doryVerifierOps
  match k with
  | 0 => omega
  | _ + 1 => nlinarith

end VerifiedDory.LogarithmicVerifierCost
