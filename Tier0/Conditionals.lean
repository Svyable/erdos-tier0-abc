/-
# Tier 0 Erdős conditionals (DZ-3)

**Status:** LEAN-CHECKED when the check log shows exit 0, 0 sorry, standard axioms only.
Otherwise WRITTEN-ONLY. Nothing here is a submission: every theorem in this file
is CONDITIONAL on an abc hypothesis (V1, single fixed `ε₀`) and is an INTERNAL
research output (PR #15 gate: full unconditional only for submission).

**What this file is:** the Tier 0 reductions of T4 as conditional Lean theorems —
#137 (k=3), #364, #366 (a)/(b)/(c), #936 (both families, `2^n ± 1` and `n! ± 1`) —
each proved from `AbcAt (1/6)` or `AbcAt (1/2)` plus the elementary radical
lemmas in `Tier0/Rad.lean` and the power forms / tail bound / factorial analytic
input in `Tier0/Abc.lean`. Conclusion type everywhere: FINITENESS, never
nonexistence. The stronger fixed-`k` factorial form (Cushing–Pascoe Thm 4.1) is
stated as a `def` only — its `x = n!` case needs Bertrand + Legendre, a separate
work package (see TIER0.md).
-/
import Tier0.Abc

set_option autoImplicit false

namespace Tier0

/-- The abc constant can be taken nonnegative: applying the hypothesis to
`1 + 1 = 2` gives `2 ≤ K * rad(2)^(1+ε₀)` with a positive right-hand factor,
so `K < 0` is impossible. -/
theorem abcAt_nonneg {ε₀ : ℝ} (habc : AbcAt ε₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε₀) := by
  obtain ⟨K, hK⟩ := habc
  refine ⟨K, ?_, hK⟩
  by_contra hneg
  have hneg : K < 0 := lt_of_not_ge hneg
  have h := hK 1 1 2 (by norm_num) (by norm_num) (Nat.coprime_one_left 1) rfl
  have hrad2 : rad (1 * 1 * 2) = 2 := by
    have e : (1 * 1 * 2 : ℕ) = 2 := by norm_num
    rw [e]
    unfold rad
    rw [Nat.Prime.primeFactors Nat.prime_two]
    simp
  rw [hrad2] at h
  have hpos : (0:ℝ) < (2:ℝ) ^ (1 + ε₀) := Real.rpow_pos_of_pos (by norm_num) _
  have hneg2 : K * (2:ℝ) ^ (1 + ε₀) < 0 := mul_neg_of_neg_of_pos hneg hpos
  have h2 : (2:ℝ) ≤ K * (2:ℝ) ^ (1 + ε₀) := by exact_mod_cast h
  linarith [h2, hneg2]

/-- The radical is invariant under squaring. -/
theorem rad_sq (m : ℕ) : rad (m ^ 2) = rad m := by
  unfold rad
  rw [Nat.primeFactors_pow m (by norm_num : (2:ℕ) ≠ 0)]

/-- Consecutive naturals are coprime. -/
theorem coprime_succ' {n : ℕ} : Nat.Coprime n (n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right n)

/-- `m - 1` is coprime to `m` for `m > 0`. -/
theorem coprime_pred {m : ℕ} (hm : 0 < m) : Nat.Coprime (m - 1) m := by
  have e : m - 1 + 1 = m := Nat.sub_add_cancel hm
  have h := coprime_succ' (n := m - 1)
  rwa [e] at h

/-- The radical of the abc triple product for #364/#137 is at most the radical
of the consecutive product: every prime dividing `n(n+2)(n+1)²` divides
`(n(n+1)(n+2))²`, whose radical is `rad (n(n+1)(n+2))`. -/
theorem rad_triple_le_rad_prod {n : ℕ} (hn : 0 < n) :
    rad (n * (n + 2) * (n + 1) ^ 2) ≤ rad (n * (n + 1) * (n + 2)) := by
  have hP : n * (n + 1) * (n + 2) ≠ 0 := by
    have h1 : n ≠ 0 := hn.ne'
    have h2 : n + 1 ≠ 0 := by omega
    have h3 : n + 2 ≠ 0 := by omega
    exact Nat.mul_ne_zero (Nat.mul_ne_zero h1 h2) h3
  have hP2 : (n * (n + 1) * (n + 2)) ^ 2 ≠ 0 := pow_ne_zero 2 hP
  have hdiv : n * (n + 2) * (n + 1) ^ 2 ∣ (n * (n + 1) * (n + 2)) ^ 2 :=
    ⟨n * (n + 2), by ring⟩
  have hdvd : rad (n * (n + 2) * (n + 1) ^ 2)
      ∣ rad ((n * (n + 1) * (n + 2)) ^ 2) :=
    rad_dvd_of_dvd hP2 hdiv
  rw [rad_sq] at hdvd
  exact Nat.le_of_dvd rad_pos hdvd

/-- Core abc bound for #364 and #137(k=3) (T4 §3, Cushing–Pascoe Thm 5.2):
if `n(n+1)(n+2)` is powerful with `n ≥ 1`, then `n ≤ K^12` under `AbcAt (1/6)`.
The abc triple is `(n(n+2), 1, (n+1)²)`; the radical is `≤ √(n(n+1)(n+2)) <
(n+1)^{3/2}`, and `((n+1)²)^12 ≤ K^12·(n+1)^21` closes by `tail_bound`. -/
theorem powerful_prod_bound {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ a b c : ℕ, 0 < a → 0 < b → Nat.Coprime a b → a + b = c →
      (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + (1 / 6 : ℝ)))
    {n : ℕ} (hn : 1 ≤ n) (hP : Powerful (n * (n + 1) * (n + 2))) :
    (n : ℝ) ≤ K ^ 12 := by
  have hn0 : 0 < n := by omega
  have hsum : n * (n + 2) + 1 = (n + 1) ^ 2 := by ring
  have habc := abc_pow_sixth hK (a := n * (n + 2)) (b := 1) (c := (n + 1) ^ 2)
    (Nat.mul_pos hn0 (by omega)) (by norm_num) (Nat.coprime_one_right _) hsum
  have hprod : n * (n + 2) * 1 * (n + 1) ^ 2 = n * (n + 2) * (n + 1) ^ 2 := by ring
  rw [hprod] at habc
  have hRle : (rad (n * (n + 2) * (n + 1) ^ 2) : ℝ) ^ 2
      ≤ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) := by
    have h1 : rad (n * (n + 2) * (n + 1) ^ 2) ≤ rad (n * (n + 1) * (n + 2)) :=
      rad_triple_le_rad_prod hn0
    have h2 : (rad (n * (n + 1) * (n + 2)) : ℝ) ^ 2
        ≤ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) :=
      rad_sq_le_of_powerful
        (Nat.mul_pos (Nat.mul_pos hn0 (by omega)) (by omega)) hP
    calc (rad (n * (n + 2) * (n + 1) ^ 2) : ℝ) ^ 2
        ≤ (rad (n * (n + 1) * (n + 2)) : ℝ) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) 2
      _ ≤ ((n * (n + 1) * (n + 2) : ℕ) : ℝ) := h2
  have hPlt : ((n * (n + 1) * (n + 2) : ℕ) : ℝ) < ((n + 1 : ℕ) : ℝ) ^ 3 := by
    have h1 : n * (n + 1) * (n + 2) < (n + 1) ^ 3 := by
      have h2 : n * (n + 2) < (n + 1) ^ 2 := by
        have e1 : n * (n + 2) = n ^ 2 + 2 * n := by ring
        have e2 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
        omega
      calc n * (n + 1) * (n + 2) = (n * (n + 2)) * (n + 1) := by ring
        _ < (n + 1) ^ 2 * (n + 1) :=
            Nat.mul_lt_mul_of_pos_right h2 (by omega : 0 < n + 1)
        _ = (n + 1) ^ 3 := by ring
    exact_mod_cast h1
  have hR14 : (rad (n * (n + 2) * (n + 1) ^ 2) : ℝ) ^ 14
      ≤ ((n + 1 : ℕ) : ℝ) ^ 21 := by
    calc (rad (n * (n + 2) * (n + 1) ^ 2) : ℝ) ^ 14
        = ((rad (n * (n + 2) * (n + 1) ^ 2) : ℝ) ^ 2) ^ 7 := by
          rw [← pow_mul]
      _ ≤ (((n * (n + 1) * (n + 2) : ℕ) : ℝ)) ^ 7 :=
          pow_le_pow_left₀ (by positivity) hRle 7
      _ ≤ (((n + 1 : ℕ) : ℝ) ^ 3) ^ 7 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hPlt.le 7
      _ = ((n + 1 : ℕ) : ℝ) ^ 21 := by rw [← pow_mul]
  have hN24 : (((n + 1) ^ 2 : ℕ) : ℝ) ^ 12 = ((n + 1 : ℕ) : ℝ) ^ 24 := by
    push_cast
    rw [← pow_mul]
  rw [hN24] at habc
  have h24 : ((n + 1 : ℕ) : ℝ) ^ 24 ≤ K ^ 12 * ((n + 1 : ℕ) : ℝ) ^ 21 :=
    le_trans habc (mul_le_mul_of_nonneg_left hR14 (pow_nonneg hK0 12))
  have h24' : ((n : ℝ) + 1) ^ 24 ≤ K ^ 12 * ((n : ℝ) + 1) ^ 21 := by
    have e : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by simp
    rw [e]
    exact h24
  exact tail_bound (Nat.cast_nonneg _) h24' (by norm_num)

/-- Erdős #137 (k=3), V1-conditional (T4 §7, DERIVED, not a literature citation):
finiteness of `n` with `n(n+1)(n+2)` powerful, under `AbcAt (1/6)`. -/
theorem erdos_137_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n * (n + 1) * (n + 2))} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := K ^ 12)
  intro n hn
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero]
    exact pow_nonneg hK0 12
  · exact powerful_prod_bound hK0 hK (by omega) hn

/-- Erdős #364, V1-conditional (T4 §3, Cushing–Pascoe Thm 5.2): FINITENESS of
triples of consecutive powerful numbers, under `AbcAt (1/6)`. This is NOT
nonexistence. -/
theorem erdos_364_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | Powerful n ∧ Powerful (n + 1) ∧ Powerful (n + 2)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := K ^ 12)
  intro n hn
  obtain ⟨h0, h1, h2⟩ := hn
  by_cases hn0 : n = 0
  · subst hn0
    simp only [Nat.cast_zero]
    exact pow_nonneg hK0 12
  · exact powerful_prod_bound hK0 hK (by omega)
      (Powerful.mul_consecutive h0 h1 h2)

/-- Erdős #366(a), V1-conditional (T4 §4.3, re-derived firsthand from a forum
comment): FINITENESS of 2-full `n` with `n+1` 3-full, under `AbcAt (1/6)`.
Bound: `n ≤ K^36`. -/
theorem erdos_366a_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | 0 < n ∧ KFull 2 n ∧ KFull 3 (n + 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := K ^ 36)
  intro n hn
  obtain ⟨hn0, h2, h3⟩ := hn
  have habc := abc_pow_sixth hK (a := n) (b := 1) (c := n + 1)
    hn0 (by norm_num) (Nat.coprime_one_right n) rfl
  have hprod : n * 1 * (n + 1) = n * (n + 1) := by ring
  rw [hprod] at habc
  have hcop : Nat.Coprime n (n + 1) := coprime_succ'
  have hrad6 : (rad (n * (n + 1)) : ℝ) ^ 6
      ≤ (n : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have e2 : ((rad n : ℝ) ^ 2) ^ 3 = (rad n : ℝ) ^ 6 := by rw [← pow_mul]
    have e3 : ((rad (n + 1) : ℝ) ^ 3) ^ 2 = (rad (n + 1) : ℝ) ^ 6 := by
      rw [← pow_mul]
    have e1 : (rad (n * (n + 1)) : ℝ) ^ 6
        = ((rad n : ℝ) ^ 2) ^ 3 * ((rad (n + 1) : ℝ) ^ 3) ^ 2 := by
      rw [rad_mul_of_coprime hcop]
      push_cast
      rw [mul_pow, ← e2, ← e3]
    calc (rad (n * (n + 1)) : ℝ) ^ 6
        = ((rad n : ℝ) ^ 2) ^ 3 * ((rad (n + 1) : ℝ) ^ 3) ^ 2 := e1
      _ ≤ (n : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2 := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ (by positivity)
              (rad_sq_le_of_powerful hn0 h2) 3
          · exact pow_le_pow_left₀ (by positivity)
              (rad_pow_le_of_kfull (by omega : 0 < n + 1) h3) 2
          · exact (by positivity : (0:ℝ) ≤ ((rad (n + 1) : ℝ) ^ 3) ^ 2)
          · exact pow_nonneg (Nat.cast_nonneg _) 3
  have h36 : ((n + 1 : ℕ) : ℝ) ^ 36
      ≤ K ^ 36 * (rad (n * (n + 1)) : ℝ) ^ 42 := by
    have h1 := pow_le_pow_left₀
      (show (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 12 by positivity) habc 3
    have eL : (((n + 1 : ℕ) : ℝ) ^ 12) ^ 3 = ((n + 1 : ℕ) : ℝ) ^ 36 := by
      rw [← pow_mul]
    have eR : (K ^ 12 * (rad (n * (n + 1)) : ℝ) ^ 14) ^ 3
        = K ^ 36 * (rad (n * (n + 1)) : ℝ) ^ 42 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [eL, eR] at h1
    exact h1
  have h42 : (rad (n * (n + 1)) : ℝ) ^ 42
      ≤ (n : ℝ) ^ 21 * ((n + 1 : ℕ) : ℝ) ^ 14 := by
    have e : (rad (n * (n + 1)) : ℝ) ^ 42
        = ((rad (n * (n + 1)) : ℝ) ^ 6) ^ 7 := by rw [← pow_mul]
    rw [e]
    calc ((rad (n * (n + 1)) : ℝ) ^ 6) ^ 7
        ≤ ((n : ℝ) ^ 3 * ((n + 1 : ℕ) : ℝ) ^ 2) ^ 7 :=
          pow_le_pow_left₀ (by positivity) hrad6 7
      _ = (n : ℝ) ^ 21 * ((n + 1 : ℕ) : ℝ) ^ 14 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  have h22 : ((n + 1 : ℕ) : ℝ) ^ 22 ≤ K ^ 36 * (n : ℝ) ^ 21 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 36
        ≤ K ^ 36 * ((n : ℝ) ^ 21 * ((n + 1 : ℕ) : ℝ) ^ 14) :=
      le_trans h36 (mul_le_mul_of_nonneg_left h42 (pow_nonneg hK0 36))
    have e : ((n + 1 : ℕ) : ℝ) ^ 36
        = ((n + 1 : ℕ) : ℝ) ^ 22 * ((n + 1 : ℕ) : ℝ) ^ 14 := by
      rw [← pow_add]
    rw [e] at h1
    have e2 : K ^ 36 * ((n : ℝ) ^ 21 * ((n + 1 : ℕ) : ℝ) ^ 14)
        = (K ^ 36 * (n : ℝ) ^ 21) * ((n + 1 : ℕ) : ℝ) ^ 14 := by ring
    rw [e2] at h1
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) ^ 14 := by positivity
    exact le_of_mul_le_mul_right h1 hpos
  have htail : (n : ℝ) ≤ K ^ 36 := by
    apply tail_bound (x := (n : ℝ)) (C := K ^ 36) (m := 22) (j := 21)
      (Nat.cast_nonneg _) _ (by norm_num)
    have e : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by simp
    rw [e]
    exact le_trans h22 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_succ n) 21)
      (pow_nonneg hK0 36))
  exact htail

/-- Erdős #366(b) (reverse direction), V1-conditional, same template as (a):
FINITENESS of 3-full `n` with `n+1` 2-full, under `AbcAt (1/6)`.
Bound: `n ≤ K^36`. (The known examples (8, 9), (12167, 12168) are consistent.) -/
theorem erdos_366b_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | 0 < n ∧ KFull 3 n ∧ KFull 2 (n + 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := K ^ 36)
  intro n hn
  obtain ⟨hn0, h3, h2⟩ := hn
  have habc := abc_pow_sixth hK (a := n) (b := 1) (c := n + 1)
    hn0 (by norm_num) (Nat.coprime_one_right n) rfl
  have hprod : n * 1 * (n + 1) = n * (n + 1) := by ring
  rw [hprod] at habc
  have hcop : Nat.Coprime n (n + 1) := coprime_succ'
  have hrad6 : (rad (n * (n + 1)) : ℝ) ^ 6
      ≤ (n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
    have e2 : ((rad n : ℝ) ^ 3) ^ 2 = (rad n : ℝ) ^ 6 := by rw [← pow_mul]
    have e3 : ((rad (n + 1) : ℝ) ^ 2) ^ 3 = (rad (n + 1) : ℝ) ^ 6 := by
      rw [← pow_mul]
    have e1 : (rad (n * (n + 1)) : ℝ) ^ 6
        = ((rad n : ℝ) ^ 3) ^ 2 * ((rad (n + 1) : ℝ) ^ 2) ^ 3 := by
      rw [rad_mul_of_coprime hcop]
      push_cast
      rw [mul_pow, ← e2, ← e3]
    calc (rad (n * (n + 1)) : ℝ) ^ 6
        = ((rad n : ℝ) ^ 3) ^ 2 * ((rad (n + 1) : ℝ) ^ 2) ^ 3 := e1
      _ ≤ (n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3 := by
          apply mul_le_mul
          · exact pow_le_pow_left₀ (by positivity)
              (rad_pow_le_of_kfull hn0 h3) 2
          · exact pow_le_pow_left₀ (by positivity)
              (rad_sq_le_of_powerful (by omega : 0 < n + 1) h2) 3
          · exact (by positivity : (0:ℝ) ≤ ((rad (n + 1) : ℝ) ^ 2) ^ 3)
          · exact pow_nonneg (Nat.cast_nonneg _) 2
  have h36 : ((n + 1 : ℕ) : ℝ) ^ 36
      ≤ K ^ 36 * (rad (n * (n + 1)) : ℝ) ^ 42 := by
    have h1 := pow_le_pow_left₀
      (show (0:ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 12 by positivity) habc 3
    have eL : (((n + 1 : ℕ) : ℝ) ^ 12) ^ 3 = ((n + 1 : ℕ) : ℝ) ^ 36 := by
      rw [← pow_mul]
    have eR : (K ^ 12 * (rad (n * (n + 1)) : ℝ) ^ 14) ^ 3
        = K ^ 36 * (rad (n * (n + 1)) : ℝ) ^ 42 := by
      rw [mul_pow, ← pow_mul, ← pow_mul]
    rw [eL, eR] at h1
    exact h1
  have h42 : (rad (n * (n + 1)) : ℝ) ^ 42
      ≤ (n : ℝ) ^ 14 * ((n + 1 : ℕ) : ℝ) ^ 21 := by
    have e : (rad (n * (n + 1)) : ℝ) ^ 42
        = ((rad (n * (n + 1)) : ℝ) ^ 6) ^ 7 := by rw [← pow_mul]
    rw [e]
    calc ((rad (n * (n + 1)) : ℝ) ^ 6) ^ 7
        ≤ ((n : ℝ) ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 3) ^ 7 :=
          pow_le_pow_left₀ (by positivity) hrad6 7
      _ = (n : ℝ) ^ 14 * ((n + 1 : ℕ) : ℝ) ^ 21 := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
  have h15 : ((n + 1 : ℕ) : ℝ) ^ 15 ≤ K ^ 36 * (n : ℝ) ^ 14 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 36
        ≤ K ^ 36 * ((n : ℝ) ^ 14 * ((n + 1 : ℕ) : ℝ) ^ 21) :=
      le_trans h36 (mul_le_mul_of_nonneg_left h42 (pow_nonneg hK0 36))
    have e : ((n + 1 : ℕ) : ℝ) ^ 36
        = ((n + 1 : ℕ) : ℝ) ^ 15 * ((n + 1 : ℕ) : ℝ) ^ 21 := by
      rw [← pow_add]
    rw [e] at h1
    have e2 : K ^ 36 * ((n : ℝ) ^ 14 * ((n + 1 : ℕ) : ℝ) ^ 21)
        = (K ^ 36 * (n : ℝ) ^ 14) * ((n + 1 : ℕ) : ℝ) ^ 21 := by ring
    rw [e2] at h1
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) ^ 21 := by positivity
    exact le_of_mul_le_mul_right h1 hpos
  have htail : (n : ℝ) ≤ K ^ 36 := by
    apply tail_bound (x := (n : ℝ)) (C := K ^ 36) (m := 15) (j := 14)
      (Nat.cast_nonneg _) _ (by norm_num)
    have e : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by simp
    rw [e]
    exact le_trans h15 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_succ n) 14)
      (pow_nonneg hK0 36))
  exact htail

/-- Erdős #366(c), V1-conditional (T4 §4.3, same template): FINITENESS of
consecutive 3-full pairs, under `AbcAt (1/6)`. Bound: `n ≤ K^12`. -/
theorem erdos_366c_finite_of_abc (habc : AbcAt (1 / 6 : ℝ)) :
    Set.Finite {n : ℕ | 0 < n ∧ KFull 3 n ∧ KFull 3 (n + 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := K ^ 12)
  intro n hn
  obtain ⟨hn0, h3, h3'⟩ := hn
  have habc := abc_pow_sixth hK (a := n) (b := 1) (c := n + 1)
    hn0 (by norm_num) (Nat.coprime_one_right n) rfl
  have hprod : n * 1 * (n + 1) = n * (n + 1) := by ring
  rw [hprod] at habc
  have hcop : Nat.Coprime n (n + 1) := coprime_succ'
  have hpow : Powerful (n * (n + 1)) := by
    intro p hp hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h | h
    · exact dvd_mul_of_dvd_left
        (dvd_trans (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (h3 p hp h)) (n + 1)
    · exact dvd_mul_of_dvd_right
        (dvd_trans (show p ^ 2 ∣ p ^ 3 from ⟨p, by ring⟩) (h3' p hp h)) n
  have hrad3 : (rad (n * (n + 1)) : ℝ) ^ 3
      ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have e : (rad (n * (n + 1)) : ℝ) ^ 3
        = (rad n : ℝ) ^ 3 * (rad (n + 1) : ℝ) ^ 3 := by
      rw [rad_mul_of_coprime hcop]
      push_cast
      rw [mul_pow]
    rw [e]
    exact mul_le_mul (rad_pow_le_of_kfull hn0 h3)
      (rad_pow_le_of_kfull (by omega : 0 < n + 1) h3')
      (pow_nonneg (Nat.cast_nonneg _) 3) (Nat.cast_nonneg _)
  have hrad2 : (rad (n * (n + 1)) : ℝ) ^ 2
      ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    have h := rad_sq_le_of_powerful
      (Nat.mul_pos hn0 (by omega : 0 < n + 1)) hpow
    have e : ((n * (n + 1) : ℕ) : ℝ) = (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
      simp
    rwa [e] at h
  have h14 : (rad (n * (n + 1)) : ℝ) ^ 14
      ≤ ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 5 := by
    have e : (rad (n * (n + 1)) : ℝ) ^ 14
        = ((rad (n * (n + 1)) : ℝ) ^ 3) ^ 4 * (rad (n * (n + 1)) : ℝ) ^ 2 := by
      ring
    rw [e]
    calc ((rad (n * (n + 1)) : ℝ) ^ 3) ^ 4 * (rad (n * (n + 1)) : ℝ) ^ 2
        ≤ ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 4 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hrad3 4) hrad2
            (by positivity) (by positivity)
      _ = ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 5 := by ring
  have h7 : ((n + 1 : ℕ) : ℝ) ^ 7 ≤ K ^ 12 * (n : ℝ) ^ 5 := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ 12
        ≤ K ^ 12 * ((n : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 5) := by
      calc ((n + 1 : ℕ) : ℝ) ^ 12
          ≤ K ^ 12 * (rad (n * (n + 1)) : ℝ) ^ 14 := habc
        _ ≤ K ^ 12 * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ^ 5 :=
            mul_le_mul_of_nonneg_left h14 (pow_nonneg hK0 12)
        _ = K ^ 12 * ((n : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 5) := by
            rw [mul_pow]
    have e : ((n + 1 : ℕ) : ℝ) ^ 12
        = ((n + 1 : ℕ) : ℝ) ^ 7 * ((n + 1 : ℕ) : ℝ) ^ 5 := by ring
    rw [e] at h1
    have e2 : K ^ 12 * ((n : ℝ) ^ 5 * ((n + 1 : ℕ) : ℝ) ^ 5)
        = (K ^ 12 * (n : ℝ) ^ 5) * ((n + 1 : ℕ) : ℝ) ^ 5 := by ring
    rw [e2] at h1
    have hpos : (0:ℝ) < ((n + 1 : ℕ) : ℝ) ^ 5 := by positivity
    exact le_of_mul_le_mul_right h1 hpos
  have htail : (n : ℝ) ≤ K ^ 12 := by
    apply tail_bound (x := (n : ℝ)) (C := K ^ 12) (m := 7) (j := 5)
      (Nat.cast_nonneg _) _ (by norm_num)
    have e : ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) := by simp
    rw [e]
    exact le_trans h7 (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (by exact_mod_cast Nat.le_succ n) 5)
      (pow_nonneg hK0 12))
  exact htail

/-- Erdős #936, exponential family, plus case, V1-conditional (T4 §5.3):
FINITENESS of `n` with `2^n + 1` powerful, under `AbcAt (1/2)`.
Bound: `n ≤ 64·K^4`. -/
theorem erdos_936_exp_plus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (2 ^ n + 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := 64 * K ^ 4)
  intro n hn
  by_cases hn1 : n = 0
  · subst hn1
    have h := hn 2 Nat.prime_two (by norm_num)
    norm_num at h
  · have hn1' : 1 ≤ n := by omega
    have hzodd : Odd (2 ^ n + 1) := odd_two_pow_add_one hn1'
    have hzpos : 0 < 2 ^ n + 1 := by positivity
    have habc := abc_pow_half hK (a := 2 ^ n) (b := 1) (c := 2 ^ n + 1)
      (by positivity) (by norm_num) (Nat.coprime_one_right _) rfl
    have hprod : 2 ^ n * 1 * (2 ^ n + 1) = 2 ^ n * (2 ^ n + 1) := by ring
    rw [hprod] at habc
    have hR : rad (2 ^ n * (2 ^ n + 1)) = 2 * rad (2 ^ n + 1) :=
      rad_two_pow_mul_odd (by omega) hzodd
    rw [hR] at habc
    have hcast : ((2 * rad (2 ^ n + 1) : ℕ) : ℝ)
        = (2:ℝ) * ((rad (2 ^ n + 1) : ℕ) : ℝ) := by simp
    rw [hcast] at habc
    have hR2 : ((2 : ℝ) * rad (2 ^ n + 1)) ^ 2
        ≤ 4 * ((2 ^ n + 1 : ℕ) : ℝ) := by
      have h1 : (rad (2 ^ n + 1) : ℝ) ^ 2 ≤ ((2 ^ n + 1 : ℕ) : ℝ) :=
        rad_sq_le_of_powerful hzpos hn
      calc ((2 : ℝ) * rad (2 ^ n + 1)) ^ 2
          = 4 * (rad (2 ^ n + 1) : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((2 ^ n + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hR6 : ((2 : ℝ) * rad (2 ^ n + 1)) ^ 6
        ≤ 64 * ((2 ^ n + 1 : ℕ) : ℝ) ^ 3 := by
      have e : ((2 : ℝ) * rad (2 ^ n + 1)) ^ 6
          = (((2 : ℝ) * rad (2 ^ n + 1)) ^ 2) ^ 3 := by rw [← pow_mul]
      rw [e]
      calc (((2 : ℝ) * rad (2 ^ n + 1)) ^ 2) ^ 3
          ≤ (4 * ((2 ^ n + 1 : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hR2 3
        _ = 64 * ((2 ^ n + 1 : ℕ) : ℝ) ^ 3 := by ring
    have hz4 : ((2 ^ n + 1 : ℕ) : ℝ) ^ 4
        ≤ K ^ 4 * (64 * ((2 ^ n + 1 : ℕ) : ℝ) ^ 3) :=
      le_trans habc (mul_le_mul_of_nonneg_left hR6 (pow_nonneg hK0 4))
    have hzle : ((2 ^ n + 1 : ℕ) : ℝ) ≤ 64 * K ^ 4 := by
      have e : ((2 ^ n + 1 : ℕ) : ℝ) ^ 4
          = ((2 ^ n + 1 : ℕ) : ℝ) * ((2 ^ n + 1 : ℕ) : ℝ) ^ 3 := by ring
      rw [e] at hz4
      have e2 : K ^ 4 * (64 * ((2 ^ n + 1 : ℕ) : ℝ) ^ 3)
          = (64 * K ^ 4) * ((2 ^ n + 1 : ℕ) : ℝ) ^ 3 := by ring
      rw [e2] at hz4
      have hpos : (0:ℝ) < ((2 ^ n + 1 : ℕ) : ℝ) ^ 3 := by positivity
      exact le_of_mul_le_mul_right hz4 hpos
    have h2n : (2 : ℝ) ^ n ≤ ((2 ^ n + 1 : ℕ) : ℝ) := by
      rw [show ((2 ^ n + 1 : ℕ) : ℝ) = (2 : ℝ) ^ n + 1 by simp]
      exact le_add_of_nonneg_right (by norm_num)
    calc (n : ℝ) ≤ (2 : ℝ) ^ n := by
          have h : n < 2 ^ n := Nat.lt_two_pow_self
          exact_mod_cast h.le
      _ ≤ ((2 ^ n + 1 : ℕ) : ℝ) := h2n
      _ ≤ 64 * K ^ 4 := hzle

/-- Erdős #936, exponential family, minus case, V1-conditional (T4 §5.3):
FINITENESS of `n` with `2^n - 1` powerful, under `AbcAt (1/2)`.
Bound: `n ≤ 64·K^4`. (`n = 0` gives `2^0 - 1 = 0`, powerful vacuously.) -/
theorem erdos_936_exp_minus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (2 ^ n - 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  apply finite_of_forall_real_le (B := 64 * K ^ 4)
  intro n hn
  by_cases hn1 : n = 0
  · subst hn1
    simp only [Nat.cast_zero]
    exact mul_nonneg (by norm_num) (pow_nonneg hK0 4)
  · have hn1' : 1 ≤ n := by omega
    have hzodd : Odd (2 ^ n - 1) := odd_two_pow_sub_one hn1'
    have h2n1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have h2n2 : 2 ≤ 2 ^ n := by
      simpa using Nat.pow_le_pow_right (show (1:ℕ) ≤ 2 by norm_num) hn1'
    have hzpos : 0 < 2 ^ n - 1 := by omega
    have habc := abc_pow_half hK (a := 2 ^ n - 1) (b := 1) (c := 2 ^ n)
      hzpos (by norm_num) (Nat.coprime_one_right _)
      (by have h2 : 1 ≤ 2 ^ n := h2n1; omega)
    have hprod : (2 ^ n - 1) * 1 * 2 ^ n = 2 ^ n * (2 ^ n - 1) := by ring
    rw [hprod] at habc
    have hR : rad (2 ^ n * (2 ^ n - 1)) = 2 * rad (2 ^ n - 1) :=
      rad_two_pow_mul_odd (by omega) hzodd
    rw [hR] at habc
    have hcast : ((2 * rad (2 ^ n - 1) : ℕ) : ℝ)
        = (2:ℝ) * ((rad (2 ^ n - 1) : ℕ) : ℝ) := by simp
    rw [hcast] at habc
    have hR2 : ((2 : ℝ) * rad (2 ^ n - 1)) ^ 2
        ≤ 4 * ((2 ^ n - 1 : ℕ) : ℝ) := by
      have h1 : (rad (2 ^ n - 1) : ℝ) ^ 2 ≤ ((2 ^ n - 1 : ℕ) : ℝ) :=
        rad_sq_le_of_powerful hzpos hn
      calc ((2 : ℝ) * rad (2 ^ n - 1)) ^ 2
          = 4 * (rad (2 ^ n - 1) : ℝ) ^ 2 := by ring
        _ ≤ 4 * ((2 ^ n - 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hR6 : ((2 : ℝ) * rad (2 ^ n - 1)) ^ 6
        ≤ 64 * ((2 ^ n - 1 : ℕ) : ℝ) ^ 3 := by
      have e : ((2 : ℝ) * rad (2 ^ n - 1)) ^ 6
          = (((2 : ℝ) * rad (2 ^ n - 1)) ^ 2) ^ 3 := by rw [← pow_mul]
      rw [e]
      calc (((2 : ℝ) * rad (2 ^ n - 1)) ^ 2) ^ 3
          ≤ (4 * ((2 ^ n - 1 : ℕ) : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (by positivity) hR2 3
        _ = 64 * ((2 ^ n - 1 : ℕ) : ℝ) ^ 3 := by ring
    have h4 : (((2 ^ n : ℕ)) : ℝ) ^ 4
        ≤ K ^ 4 * (64 * ((2 ^ n - 1 : ℕ) : ℝ) ^ 3) :=
      le_trans habc (mul_le_mul_of_nonneg_left hR6 (pow_nonneg hK0 4))
    have hle : ((2 : ℝ) ^ n) ^ 4 ≤ K ^ 4 * (64 * ((2 : ℝ) ^ n) ^ 3) := by
      have e1 : (((2 ^ n : ℕ)) : ℝ) = (2 : ℝ) ^ n := by simp
      rw [e1] at h4
      have e2 : ((2 ^ n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ n := by
        have e3 : ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n - 1 := by
          rw [Nat.cast_sub h2n1]; simp
        rw [e3]
        have hpos : (0:ℝ) < (2 : ℝ) ^ n := by positivity
        linarith
      calc ((2 : ℝ) ^ n) ^ 4
          ≤ K ^ 4 * (64 * ((2 ^ n - 1 : ℕ) : ℝ) ^ 3) := h4
        _ ≤ K ^ 4 * (64 * ((2 : ℝ) ^ n) ^ 3) := by
            apply mul_le_mul_of_nonneg_left _ (pow_nonneg hK0 4)
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            exact pow_le_pow_left₀ (by positivity) e2.le 3
    have h2n : (2 : ℝ) ^ n ≤ 64 * K ^ 4 := by
      have e : ((2 : ℝ) ^ n) ^ 4 = (2 : ℝ) ^ n * ((2 : ℝ) ^ n) ^ 3 := by ring
      rw [e] at hle
      have e2 : K ^ 4 * (64 * ((2 : ℝ) ^ n) ^ 3)
          = (64 * K ^ 4) * ((2 : ℝ) ^ n) ^ 3 := by ring
      rw [e2] at hle
      have hpos : (0:ℝ) < ((2 : ℝ) ^ n) ^ 3 := by positivity
      exact le_of_mul_le_mul_right hle hpos
    calc (n : ℝ) ≤ (2 : ℝ) ^ n := by
          have h : n < 2 ^ n := Nat.lt_two_pow_self
          exact_mod_cast h.le
      _ ≤ 64 * K ^ 4 := h2n

/-- Erdős #936, factorial family, plus case, V1-conditional (T4 §5.3,
Cushing–Pascoe Thm 4.1, `k = 1`): FINITENESS of `n` with `n! + 1` powerful,
under `AbcAt (1/2)`. The bound is the `N` from
`primorial_pow_mul_lt_factorial_eventually`. -/
theorem erdos_936_factorial_plus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n.factorial + 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  obtain ⟨N, hN⟩ := primorial_pow_mul_lt_factorial_eventually (K ^ 4)
  apply finite_of_forall_real_le (B := (N : ℝ))
  intro n hn
  by_cases hnN : n < N
  · exact_mod_cast hnN.le
  · rw [not_lt] at hnN
    exfalso
    have hfactpos : 0 < n.factorial := Nat.factorial_pos n
    have hxpos : 0 < n.factorial + 1 := by omega
    have habc := abc_pow_half hK (a := n.factorial) (b := 1) (c := n.factorial + 1)
      hfactpos (by norm_num) (Nat.coprime_one_right _) rfl
    have hprod : n.factorial * 1 * (n.factorial + 1)
        = n.factorial * (n.factorial + 1) := by ring
    rw [hprod] at habc
    have hcop : Nat.Coprime n.factorial (n.factorial + 1) := coprime_succ'
    have hR : rad (n.factorial * (n.factorial + 1))
        = primorial n * rad (n.factorial + 1) := by
      rw [rad_mul_of_coprime hcop, rad_factorial]
    rw [hR] at habc
    have hcast : ((primorial n * rad (n.factorial + 1) : ℕ) : ℝ)
        = (primorial n : ℝ) * ((rad (n.factorial + 1) : ℕ) : ℝ) := by simp
    rw [hcast] at habc
    have hR6 : ((primorial n : ℝ) * rad (n.factorial + 1)) ^ 6
        ≤ (primorial n : ℝ) ^ 6 * ((n.factorial + 1 : ℕ) : ℝ) ^ 3 := by
      have h1 : (rad (n.factorial + 1) : ℝ) ^ 2
          ≤ ((n.factorial + 1 : ℕ) : ℝ) :=
        rad_sq_le_of_powerful hxpos hn
      calc ((primorial n : ℝ) * rad (n.factorial + 1)) ^ 6
          = (primorial n : ℝ) ^ 6 * ((rad (n.factorial + 1) : ℝ) ^ 2) ^ 3 := by
            rw [mul_pow, ← pow_mul]
        _ ≤ (primorial n : ℝ) ^ 6 * ((n.factorial + 1 : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h1 3)
              (pow_nonneg (Nat.cast_nonneg _) 6)
    have hx4 : ((n.factorial + 1 : ℕ) : ℝ) ^ 4
        ≤ K ^ 4 * ((primorial n : ℝ) ^ 6 * ((n.factorial + 1 : ℕ) : ℝ) ^ 3) :=
      le_trans habc (mul_le_mul_of_nonneg_left hR6 (pow_nonneg hK0 4))
    have hxle : ((n.factorial + 1 : ℕ) : ℝ) ≤ K ^ 4 * (primorial n : ℝ) ^ 6 := by
      have e : ((n.factorial + 1 : ℕ) : ℝ) ^ 4
          = ((n.factorial + 1 : ℕ) : ℝ) * ((n.factorial + 1 : ℕ) : ℝ) ^ 3 := by ring
      rw [e] at hx4
      have e2 : K ^ 4 * ((primorial n : ℝ) ^ 6 * ((n.factorial + 1 : ℕ) : ℝ) ^ 3)
          = (K ^ 4 * (primorial n : ℝ) ^ 6) * ((n.factorial + 1 : ℕ) : ℝ) ^ 3 := by
        ring
      rw [e2] at hx4
      have hpos : (0:ℝ) < ((n.factorial + 1 : ℕ) : ℝ) ^ 3 := by positivity
      exact le_of_mul_le_mul_right hx4 hpos
    have hlt : (n.factorial : ℝ) < K ^ 4 * (primorial n : ℝ) ^ 6 := by
      have e : (n.factorial : ℝ) < ((n.factorial + 1 : ℕ) : ℝ) := by
        have e2 : ((n.factorial + 1 : ℕ) : ℝ) = (n.factorial : ℝ) + 1 := by simp
        rw [e2]
        linarith [Nat.cast_nonneg (α := ℝ) n.factorial]
      exact lt_of_lt_of_le e hxle
    have hN' := hN n hnN
    have e3 : K ^ 4 * (primorial n : ℝ) ^ 6 = (primorial n : ℝ) ^ 6 * K ^ 4 := by ring
    linarith [hlt, hN', e3]

/-- Erdős #936, factorial family, minus case, V1-conditional (T4 §5.3,
Cushing–Pascoe Thm 4.1, `k = 1`): FINITENESS of `n` with `n! - 1` powerful,
under `AbcAt (1/2)`. (`n = 0, 1` give `n! - 1 = 0`, powerful vacuously.) -/
theorem erdos_936_factorial_minus_of_abc (habc : AbcAt (1 / 2 : ℝ)) :
    Set.Finite {n : ℕ | Powerful (n.factorial - 1)} := by
  obtain ⟨K, hK0, hK⟩ := abcAt_nonneg habc
  obtain ⟨N, hN⟩ := primorial_pow_mul_lt_factorial_eventually (K ^ 4)
  apply finite_of_forall_real_le (B := (N : ℝ) + 2)
  intro n hn
  by_cases hnN : n < N + 2
  · exact_mod_cast hnN.le
  · rw [not_lt] at hnN
    exfalso
    have hn2 : 2 ≤ n := by omega
    have hfact : 1 ≤ n.factorial := Nat.factorial_pos n
    have hxpos : 0 < n.factorial - 1 := by
      have h2 : 2 ≤ n.factorial := by
        calc (2:ℕ) = Nat.factorial 2 := by norm_num
          _ ≤ n.factorial := Nat.factorial_le hn2
      omega
    have habc := abc_pow_half hK (a := n.factorial - 1) (b := 1) (c := n.factorial)
      hxpos (by norm_num) (Nat.coprime_one_right _)
      (by have h2 : 1 ≤ n.factorial := hfact; omega)
    have hprod : (n.factorial - 1) * 1 * n.factorial
        = (n.factorial - 1) * n.factorial := by ring
    rw [hprod] at habc
    have hcop : Nat.Coprime (n.factorial - 1) n.factorial :=
      coprime_pred (by omega : 0 < n.factorial)
    have hR : rad ((n.factorial - 1) * n.factorial)
        = rad (n.factorial - 1) * primorial n := by
      rw [rad_mul_of_coprime hcop, rad_factorial]
    rw [hR] at habc
    have hcast : ((rad (n.factorial - 1) * primorial n : ℕ) : ℝ)
        = ((rad (n.factorial - 1) : ℕ) : ℝ) * (primorial n : ℝ) := by simp
    rw [hcast] at habc
    have h1 : (rad (n.factorial - 1) : ℝ) ^ 2 ≤ ((n.factorial - 1 : ℕ) : ℝ) :=
      rad_sq_le_of_powerful hxpos hn
    have hR6 : ((rad (n.factorial - 1) : ℝ) * (primorial n : ℝ)) ^ 6
        ≤ (primorial n : ℝ) ^ 6 * ((n.factorial : ℕ) : ℝ) ^ 3 := by
      calc ((rad (n.factorial - 1) : ℝ) * (primorial n : ℝ)) ^ 6
          = (primorial n : ℝ) ^ 6 * ((rad (n.factorial - 1) : ℝ) ^ 2) ^ 3 := by
            rw [mul_comm, mul_pow, ← pow_mul]
        _ ≤ (primorial n : ℝ) ^ 6 * ((n.factorial - 1 : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h1 3)
              (pow_nonneg (Nat.cast_nonneg _) 6)
        _ ≤ (primorial n : ℝ) ^ 6 * ((n.factorial : ℕ) : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity)
                (by exact_mod_cast Nat.sub_le _ _ :
                  ((n.factorial - 1 : ℕ) : ℝ) ≤ (n.factorial : ℝ)) 3)
              (pow_nonneg (Nat.cast_nonneg _) 6)
    have h4 : ((n.factorial : ℕ) : ℝ) ^ 4
        ≤ K ^ 4 * ((primorial n : ℝ) ^ 6 * ((n.factorial : ℕ) : ℝ) ^ 3) :=
      le_trans habc (mul_le_mul_of_nonneg_left hR6 (pow_nonneg hK0 4))
    have hle : (n.factorial : ℝ) ≤ K ^ 4 * (primorial n : ℝ) ^ 6 := by
      have e : ((n.factorial : ℕ) : ℝ) ^ 4
          = (n.factorial : ℝ) * ((n.factorial : ℕ) : ℝ) ^ 3 := by ring
      rw [e] at h4
      have e2 : K ^ 4 * ((primorial n : ℝ) ^ 6 * ((n.factorial : ℕ) : ℝ) ^ 3)
          = (K ^ 4 * (primorial n : ℝ) ^ 6) * ((n.factorial : ℕ) : ℝ) ^ 3 := by ring
      rw [e2] at h4
      have hpos : (0:ℝ) < ((n.factorial : ℕ) : ℝ) ^ 3 := by positivity
      exact le_of_mul_le_mul_right h4 hpos
    have hnN' : N ≤ n := by omega
    have hN' := hN n hnN'
    have e3 : K ^ 4 * (primorial n : ℝ) ^ 6 = (primorial n : ℝ) ^ 6 * K ^ 4 := by ring
    linarith [hle, hN', e3]

/-- Erdős #936, factorial family, fixed-`k` form (Cushing–Pascoe Thm 4.1):
statement only, as a `def`, NOT a theorem. The `j ≠ 0` cases follow the
arguments of `erdos_936_factorial_plus_of_abc` / `..._minus_of_abc`; the
remaining `x = n!` case needs Bertrand's postulate + Legendre's formula (a
prime in `(n/2, n]` occurs exactly once in `n!`), which is a separate work
package. See TIER0.md. -/
def Erdos936FactorialFixedK (k : ℕ) : Prop :=
  Set.Finite {x : ℕ | Powerful x ∧ ∃ n : ℕ,
    (x : ℤ) - (n.factorial : ℤ) ≤ k ∧ (n.factorial : ℤ) - (x : ℤ) ≤ k}

end Tier0

#print axioms Tier0.abcAt_nonneg
#print axioms Tier0.rad_sq
#print axioms Tier0.coprime_pred
#print axioms Tier0.rad_triple_le_rad_prod
#print axioms Tier0.powerful_prod_bound
#print axioms Tier0.erdos_137_finite_of_abc
#print axioms Tier0.erdos_364_finite_of_abc
#print axioms Tier0.erdos_366a_finite_of_abc
#print axioms Tier0.erdos_366b_finite_of_abc
#print axioms Tier0.erdos_366c_finite_of_abc
#print axioms Tier0.erdos_936_exp_plus_of_abc
#print axioms Tier0.erdos_936_exp_minus_of_abc
#print axioms Tier0.erdos_936_factorial_plus_of_abc
#print axioms Tier0.erdos_936_factorial_minus_of_abc
