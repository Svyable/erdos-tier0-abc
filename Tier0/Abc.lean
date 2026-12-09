/-
# V1 (single-ε abc) + power forms + tail bound + factorial analytic input (DZ-3)

**Status:** LEAN-CHECKED when the check log shows exit 0, 0 sorry, standard axioms only.
Otherwise WRITTEN-ONLY. Nothing here is a submission: the conditional theorems built
on this file are INTERNAL research outputs (PR #15 gate: full unconditional only).

**What this file is:** the exact V1 hypothesis (T4 §0, single fixed `ε₀`), its
cleared-denominator power forms (the one `Real.rpow` manipulation, done once here),
the shared tail lemma that finishes every Tier 0 reduction, and the analytic input
for the factorial family (`(n#)^6` is eventually `< n!`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorial.BigOperators
import Tier0.Rad

set_option autoImplicit false

namespace Tier0

/-- Single-ε abc (variant V1, T4 §0) at `ε₀`: `∃ K, ∀ coprime a+b=c, c ≤ K * rad(abc)^(1+ε₀)`.
This is an INTERNAL HYPOTHESIS. A theorem proved from `AbcAt` is a conditional
result, not a submission (PR #15 gate: full unconditional only for submission). -/
def AbcAt (ε₀ : ℝ) : Prop :=
  ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
    (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε₀)

/-- Cleared-denominator form of `AbcAt (1/6)`: from `c ≤ K * R^(7/6)` get
`c^12 ≤ K^12 * R^14`. This is the only `Real.rpow` manipulation in the Tier 0
development; everything downstream uses integer powers. -/
theorem abc_pow_sixth {K : ℝ}
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + (1 / 6 : ℝ)))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hsum : a + b = c) :
    (c : ℝ) ^ 12 ≤ K ^ 12 * (rad (a * b * c) : ℝ) ^ 14 := by
  have hR : (0:ℝ) ≤ (rad (a * b * c) : ℝ) := Nat.cast_nonneg _
  have h1 := hK a b c ha hb hab hsum
  have h2 : (c : ℝ) ^ 12 ≤ (K * (rad (a * b * c) : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ 12 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 12
  rw [mul_pow] at h2
  have h3 : ((rad (a * b * c) : ℝ) ^ (1 + (1 / 6 : ℝ))) ^ 12
      = (rad (a * b * c) : ℝ) ^ 14 := by
    rw [← Real.rpow_natCast _ 14]
    conv_lhs => rw [← Real.rpow_natCast _ 12, ← Real.rpow_mul hR]
    congr 1
    norm_num
  rw [h3] at h2
  exact h2

/-- Cleared-denominator form of `AbcAt (1/2)`: from `c ≤ K * R^(3/2)` get
`c^4 ≤ K^4 * R^6`. -/
theorem abc_pow_half {K : ℝ}
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + (1 / 2 : ℝ)))
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hab : Nat.Coprime a b) (hsum : a + b = c) :
    (c : ℝ) ^ 4 ≤ K ^ 4 * (rad (a * b * c) : ℝ) ^ 6 := by
  have hR : (0:ℝ) ≤ (rad (a * b * c) : ℝ) := Nat.cast_nonneg _
  have h1 := hK a b c ha hb hab hsum
  have h2 : (c : ℝ) ^ 4 ≤ (K * (rad (a * b * c) : ℝ) ^ (1 + (1 / 2 : ℝ))) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) h1 4
  rw [mul_pow] at h2
  have h3 : ((rad (a * b * c) : ℝ) ^ (1 + (1 / 2 : ℝ))) ^ 4
      = (rad (a * b * c) : ℝ) ^ 6 := by
    rw [← Real.rpow_natCast _ 6]
    conv_lhs => rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hR]
    congr 1
    norm_num
  rw [h3] at h2
  exact h2

/-- Tail lemma: from `(x+1)^m ≤ C * (x+1)^j` with `x ≥ 0`, `j < m`, conclude `x ≤ C`.
This is the common final step of the Tier 0 reductions: after the abc power form
and the radical bounds, the remaining inequality has exactly this shape. -/
theorem tail_bound {x C : ℝ} {m j : ℕ} (hx : 0 ≤ x)
    (h : (x + 1) ^ m ≤ C * (x + 1) ^ j) (hjm : j < m) : x ≤ C := by
  have hx1 : (1:ℝ) ≤ x + 1 := by linarith
  have hpos : (0:ℝ) < (x + 1) ^ j := by positivity
  have e : (x + 1) ^ m = (x + 1) ^ (m - j) * (x + 1) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm.le]
  rw [e] at h
  have h1 : (x + 1) ^ (m - j) ≤ C := le_of_mul_le_mul_right h hpos
  have h2 : x + 1 ≤ (x + 1) ^ (m - j) := by
    have hm : 1 ≤ m - j := by omega
    calc x + 1 = (x + 1) ^ 1 := (pow_one _).symm
      _ ≤ (x + 1) ^ (m - j) := pow_le_pow_right₀ hx1 hm
  linarith [h2.trans h1]

/-- If every `n` in a set satisfies `(n:ℝ) ≤ B`, the set is finite. -/
theorem finite_of_forall_real_le {s : Set ℕ} {B : ℝ} (h : ∀ n ∈ s, (n : ℝ) ≤ B) :
    s.Finite := by
  obtain ⟨M, hM⟩ := exists_nat_gt B
  apply Set.Finite.subset (Set.finite_le_nat M)
  intro n hn
  have h2 : (n : ℝ) < M := lt_of_le_of_lt (h n hn) hM
  exact Nat.cast_le.mp h2.le

/-- `n! ≥ 2^(13*(n-8191))` for `n ≥ 8191`: the factors from 8191 to `n` are each
`≥ 8192 = 2^13`. -/
theorem factorial_ge_two_pow {n : ℕ} (hn : 8191 ≤ n) :
    2 ^ (13 * (n - 8191)) ≤ n.factorial := by
  have h1 : n.factorial
      = Nat.factorial 8191 * ∏ i ∈ Finset.range (n - 8191), (8191 + i + 1) := by
    have hsplit := Finset.prod_range_add (fun i => i + 1) 8191 (n - 8191)
    rw [Nat.add_sub_cancel' hn] at hsplit
    rw [Nat.factorial_eq_prod_range_add_one, Nat.factorial_eq_prod_range_add_one]
    exact hsplit
  have h2 : (8192 : ℕ) ^ (n - 8191)
      ≤ ∏ i ∈ Finset.range (n - 8191), (8191 + i + 1) := by
    have e : (8192 : ℕ) ^ (n - 8191)
        = ∏ _i ∈ Finset.range (n - 8191), 8192 := by
      rw [Finset.prod_const, Finset.card_range]
    rw [e]
    apply Finset.prod_le_prod
    · intro i _
      omega
  calc 2 ^ (13 * (n - 8191)) = 8192 ^ (n - 8191) := by
        rw [show (8192 : ℕ) = 2 ^ 13 by norm_num, ← pow_mul]
    _ ≤ Nat.factorial 8191 * ∏ i ∈ Finset.range (n - 8191), (8191 + i + 1) :=
        le_trans h2 (Nat.le_mul_of_pos_left _ (Nat.factorial_pos 8191))
    _ = n.factorial := h1.symm

/-- Analytic input for the factorial family (L-primorial, quantitative form): for
any fixed real `C`, eventually `(n#)^6 * C < n!`. The point is that `n!` beats any
fixed exponential times `(n#)^6 ≤ 4^(6n) = 2^(12n)`, since `n! ≥ 2^(13(n-8191))`
for `n ≥ 8191`. -/
theorem primorial_pow_mul_lt_factorial_eventually (C : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, (primorial n : ℝ) ^ 6 * C < (n.factorial : ℝ) := by
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt |C| (show (1:ℝ) < 2 by norm_num)
  refine ⟨13 * 8191 + M + 1, fun n hn => ?_⟩
  have hn8191 : 8191 ≤ n := by omega
  have h1 : (primorial n : ℝ) ^ 6 ≤ (2:ℝ) ^ (12 * n) := by
    have h2 : (primorial n : ℝ) ≤ (4:ℝ) ^ n := by exact_mod_cast primorial_le_four_pow n
    calc (primorial n : ℝ) ^ 6 ≤ ((4:ℝ) ^ n) ^ 6 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h2 6
      _ = (2:ℝ) ^ (12 * n) := by
          rw [← pow_mul, show (4:ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
          congr 1
          ring
  have h2 : (2:ℝ) ^ (13 * (n - 8191)) ≤ (n.factorial : ℝ) := by
    exact_mod_cast factorial_ge_two_pow hn8191
  have hC : |C| < (2:ℝ) ^ (n - 13 * 8191) := by
    have hMn : M < n - 13 * 8191 := by omega
    calc |C| < (2:ℝ) ^ M := hM
      _ ≤ (2:ℝ) ^ (n - 13 * 8191) := pow_le_pow_right₀ (by norm_num) hMn.le
  have h3 : (2:ℝ) ^ (12 * n) * |C| < (2:ℝ) ^ (13 * (n - 8191)) := by
    have e : (2:ℝ) ^ (12 * n) * (2:ℝ) ^ (n - 13 * 8191) = (2:ℝ) ^ (13 * (n - 8191)) := by
      rw [← pow_add, show 12 * n + (n - 13 * 8191) = 13 * (n - 8191) by omega]
    rw [← e]
    exact mul_lt_mul_of_pos_left hC (by positivity)
  calc (primorial n : ℝ) ^ 6 * C ≤ (primorial n : ℝ) ^ 6 * |C| :=
        mul_le_mul_of_nonneg_left (le_abs_self C) (pow_nonneg (Nat.cast_nonneg _) 6)
    _ ≤ (2:ℝ) ^ (12 * n) * |C| :=
        mul_le_mul_of_nonneg_right h1 (abs_nonneg C)
    _ < (2:ℝ) ^ (13 * (n - 8191)) := h3
    _ ≤ (n.factorial : ℝ) := h2

end Tier0

#print axioms Tier0.abc_pow_sixth
#print axioms Tier0.abc_pow_half
#print axioms Tier0.tail_bound
#print axioms Tier0.finite_of_forall_real_le
#print axioms Tier0.factorial_ge_two_pow
#print axioms Tier0.primorial_pow_mul_lt_factorial_eventually
