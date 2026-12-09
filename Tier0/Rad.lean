/-
# Tier 0 radical API (DZ-3)

**Status:** LEAN-CHECKED when the check log shows exit 0, 0 sorry, standard axioms only.
Otherwise WRITTEN-ONLY. Nothing here is a submission: the conditional theorems built
on this file are INTERNAL research outputs (PR #15 gate: full unconditional only).

**What this file is:** the elementary radical lemmas shared by the Tier 0 Erdős
reductions (T4). The single most-shared lemma in the graph: `rad x ≤ √x` for
powerful `x` (6 consumers: #364, #366, #936, #137, #938, 4-powerful `a+b=c`).

Definitions match T4 exactly: `rad n = ∏ p ∈ n.primeFactors, p`; `Powerful` is
2-full; `KFull k` is k-full.
-/
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.NumberTheory.Primorial
import Mathlib.Basic.Real.Basic

set_option autoImplicit false

namespace Tier0

/-- Radical of `n`: the product of its distinct prime factors. `rad 1 = 1`, `rad 0 = 1`. -/
noncomputable def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- `n` is `k`-full: every prime divisor occurs to exponent at least `k`. -/
def KFull (k n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p ^ k ∣ n

/-- `n` is powerful (squarefull): every prime divisor occurs at least squared. -/
def Powerful (n : ℕ) : Prop := KFull 2 n

theorem rad_ne_zero {n : ℕ} : rad n ≠ 0 := by
  rw [rad]
  exact Finset.prod_ne_zero_iff.mpr (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)

theorem rad_pos {n : ℕ} : 0 < rad n := Nat.pos_of_ne_zero rad_ne_zero

/-- Factorisation of the radical: it is 1 on primes dividing `n`, 0 elsewhere. -/
theorem rad_factorization_apply (n q : ℕ) :
    (rad n).factorization q = if q ∈ n.primeFactors then 1 else 0 := by
  have hrad : (rad n).factorization = ∑ p ∈ n.primeFactors, Finsupp.single p 1 := by
    rw [rad, Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    exact Finset.sum_congr rfl (fun p hp => (Nat.prime_of_mem_primeFactors hp).factorization)
  rw [hrad, Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  exact Finset.sum_ite_eq' _ _ _

/-- **L-rad-kfull (T4 shared lemma).** If every prime dividing `n` divides it to
exponent `≥ k`, then `rad n ^ k ∣ n`. -/
theorem rad_pow_dvd_of_kfull {k n : ℕ} (hn : n ≠ 0) (h : KFull k n) :
    rad n ^ k ∣ n := by
  have h0 : rad n ^ k ≠ 0 := pow_ne_zero k rad_ne_zero
  rw [← Nat.factorization_le_iff_dvd h0 hn, Nat.factorization_pow, Finsupp.le_def]
  intro q
  rw [Finsupp.smul_apply, smul_eq_mul, rad_factorization_apply]
  by_cases hq : q ∈ n.primeFactors
  · simp only [hq, ite_true, mul_one]
    have hqprime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ n := (Nat.mem_primeFactors.mp hq).2.1
    exact (Nat.Prime.pow_dvd_iff_le_factorization hqprime hn).mp (h q hqprime hqdvd)
  · simp only [hq, ite_false, mul_zero]
    exact Nat.zero_le _

/-- **L-rad-pow (T4 shared lemma, the one with six consumers).** For powerful `n`,
`rad n ^ 2 ∣ n`. -/
theorem rad_sq_dvd_of_powerful {n : ℕ} (hn : n ≠ 0) (h : Powerful n) :
    rad n ^ 2 ∣ n :=
  rad_pow_dvd_of_kfull hn h

/-- `rad n ≤ √n` for powerful `n` (natural-number form). -/
theorem rad_le_sqrt_of_powerful {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    rad n ≤ Nat.sqrt n := by
  rw [Nat.le_sqrt']
  exact Nat.le_of_dvd hn (rad_sq_dvd_of_powerful hn.ne' h)

/-- Real form of L-rad-kfull: `(rad n)^k ≤ n`. -/
theorem rad_pow_le_of_kfull {k n : ℕ} (hn : 0 < n) (h : KFull k n) :
    (rad n : ℝ) ^ k ≤ (n : ℝ) := by
  have hle : rad n ^ k ≤ n := Nat.le_of_dvd hn (rad_pow_dvd_of_kfull hn.ne' h)
  exact_mod_cast hle

/-- Real form of L-rad-pow: `(rad n)^2 ≤ n` for powerful `n`. -/
theorem rad_sq_le_of_powerful {n : ℕ} (hn : 0 < n) (h : Powerful n) :
    (rad n : ℝ) ^ 2 ≤ (n : ℝ) :=
  rad_pow_le_of_kfull hn h

/-- The radical is multiplicative on coprime pairs. -/
theorem rad_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    rad (a * b) = rad a * rad b := by
  simp only [rad, Nat.Coprime.primeFactors_mul h,
    Finset.prod_union h.disjoint_primeFactors]

/-- The radical is monotone under divisibility. -/
theorem rad_dvd_of_dvd {a b : ℕ} (hb : b ≠ 0) (h : a ∣ b) :
    rad a ∣ rad b := by
  apply Finset.prod_dvd_prod_of_subset
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, hp.2.1.trans h, hb⟩

/-- `rad (n!) = n#` (the primorial): the primes dividing `n!` are exactly the
primes `≤ n`. -/
theorem rad_factorial (n : ℕ) : rad (n.factorial) = primorial n := by
  have hset : (n.factorial).primeFactors = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hp, hdvd, -⟩
      exact ⟨Nat.lt_succ_of_le ((Nat.Prime.dvd_factorial hp).mp hdvd), hp⟩
    · rintro ⟨hlt, hp⟩
      exact ⟨hp, (Nat.Prime.dvd_factorial hp).mpr (Nat.le_of_lt_succ hlt),
        Nat.factorial_ne_zero n⟩
  simp only [rad, primorial, hset]

/-- `rad (2^n) = 2` for `n ≠ 0`. -/
theorem rad_two_pow {n : ℕ} (hn : n ≠ 0) : rad (2 ^ n) = 2 := by
  rw [rad, Nat.primeFactors_pow 2 hn, Nat.Prime.primeFactors Nat.prime_two]
  simp

/-- `2^n` is coprime to any odd `z`. -/
theorem coprime_two_pow_of_odd {n : ℕ} {z : ℕ} (hz : Odd z) : Nat.Coprime (2 ^ n) z := by
  apply Nat.Coprime.pow_left
  have h2 : ¬ (2 ∣ z) := by
    rintro ⟨c, rfl⟩
    obtain ⟨k, hk⟩ := hz
    omega
  exact (Nat.prime_two).coprime_iff_not_dvd.mpr h2

/-- `rad (2^n * z) = 2 * rad z` for odd `z`. -/
theorem rad_two_pow_mul_odd {n : ℕ} {z : ℕ} (hn : n ≠ 0) (hz : Odd z) :
    rad (2 ^ n * z) = 2 * rad z := by
  rw [rad_mul_of_coprime (coprime_two_pow_of_odd hz), rad_two_pow hn]

/-- `2^n - 1` is odd for `n ≥ 1`. -/
theorem odd_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) : Odd (2 ^ n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
  refine ⟨2 ^ m - 1, ?_⟩
  rw [pow_succ]
  omega

/-- `2^n + 1` is odd for `n ≥ 1`. -/
theorem odd_two_pow_add_one {n : ℕ} (hn : 1 ≤ n) : Odd (2 ^ n + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  refine ⟨2 ^ m, ?_⟩
  rw [pow_succ]
  ring

/-- The product of three consecutive powerful numbers is powerful: every prime
dividing the product divides one factor, where it occurs squared. -/
theorem Powerful.mul_consecutive {n : ℕ} (h0 : Powerful n) (h1 : Powerful (n + 1))
    (h2 : Powerful (n + 2)) : Powerful (n * (n + 1) * (n + 2)) := by
  intro p hp hdvd
  rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · exact dvd_trans (h0 p hp h) ⟨(n + 1) * (n + 2), by ring⟩
    · exact dvd_trans (h1 p hp h) ⟨n * (n + 2), by ring⟩
  · exact dvd_trans (h2 p hp h) ⟨n * (n + 1), by ring⟩

end Tier0

#print axioms Tier0.rad_pow_dvd_of_kfull
#print axioms Tier0.rad_sq_dvd_of_powerful
#print axioms Tier0.rad_le_sqrt_of_powerful
#print axioms Tier0.rad_pow_le_of_kfull
#print axioms Tier0.rad_sq_le_of_powerful
#print axioms Tier0.rad_mul_of_coprime
#print axioms Tier0.rad_dvd_of_dvd
#print axioms Tier0.rad_factorial
#print axioms Tier0.rad_two_pow
#print axioms Tier0.rad_two_pow_mul_odd
#print axioms Tier0.Powerful.mul_consecutive
