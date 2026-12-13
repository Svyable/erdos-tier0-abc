import PrimeCoordinate
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten
open Finset

/-- On 1+b=2^m with 3 | b, put e=v₃(b).
The two coordinates give the same nonzero value on b and 2^m. -/
noncomputable def pair (b m p : ℕ) : ℤ :=
  if p=2 then ((b*b.factorization 3:ℕ):ℤ)
  else if p=3 then ((3*(2^m/2)*m:ℕ):ℤ) else 0

theorem even_three {b m : ℕ} (he : Even m) (hs : 1+b=2^m) : 3 ∣ b := by
  obtain ⟨j,hj⟩ := he
  have he' : m=2*j := by omega
  have h := Nat.sub_dvd_pow_sub_pow 4 1 j
  rw [one_pow, show 4 = 2^2 by decide, ← pow_mul, ← he', ← hs] at h
  simpa using h

theorem two_sites {b m : ℕ} (hm : 0<m) (he : Even m) (hs : 1+b=2^m) :
    AdditiveAt (pair b m) 1 b (2^m) ∧ wr (pair b m) 1 b ≠ 0 ∧
    active (pair b m) b = ∅ ∧ (∀ p, p≠2 → p≠3 → pair b m p=0) ∧
    (∀ p, (pair b m p).natAbs ≤ 3*m*2^m) := by
  have hbig : 1 < 2^m := one_lt_pow₀ (by decide) hm.ne'
  have hb : 0<b := by omega
  have hd := even_three he hs
  have h3 : 3 ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,hd,hb.ne'⟩
  have h2 : 2 ∣ 2^m := (dvd_refl _).pow hm.ne'
  have hnot : ¬ 2 ∣ b := by omega
  have hpos := Nat.div_pos (show 2 ≤ 2^m by omega) (show 0<2 by decide)
  have hval : 0 < b.factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization hb.ne').mp (by simpa using hd)
  have hsmall : b.factorization 3 < m := by
    by_contra! hn
    have h3d := (Nat.prime_three.pow_dvd_iff_le_factorization hb.ne').mpr hn
    have h3b := Nat.le_of_dvd hb h3d
    have : (2:ℕ)^m ≤ 3^m := Nat.pow_le_pow_left (by decide) m
    omega
  have hz (p : ℕ) (hp : p ∈ b.primeFactors) (h : p≠3) : pair b m p=0 := by
    have hne : p≠2 := fun hh => hnot (hh ▸ Nat.dvd_of_mem_primeFactors hp)
    simp [pair,hne,h]
  have ha : AdditiveAt (pair b m) 1 b (2^m) := by
    rw [AdditiveAt,deriv_one,zero_add,power_eval Nat.prime_two hm]
    unfold deriv
    rw [sum_eq_single_of_mem 3 h3 (fun p hp h => by rw [coeff,hz p hp h,mul_zero,mul_zero])]
    have heq : ((b/3:ℕ):ℤ)*3 = (b:ℤ) := by exact_mod_cast Nat.div_mul_cancel hd
    simp only [coeff,pair, if_true, if_neg (by decide : (3:ℕ) ≠ 2), Nat.cast_mul, Nat.cast_ofNat]
    linear_combination ((b.factorization 3 : ℤ) * ((2^m/2:ℕ):ℤ) * m) * heq
  refine ⟨ha,?_,?_,fun p h g => by simp [pair,h,g],?_⟩
  · rw [wr_one,coordinate_eval Nat.prime_two hm ha]
    simp only [pair, if_true]
    positivity
  · apply eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp',hu⟩ := mem_filter.mp hp
    apply hu
    by_cases h : p=3
    · subst p
      simp [coeff,pair]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    · simp [coeff,hz p hp' h]
  · intro p
    unfold pair
    split_ifs
    · rw [Int.natAbs_natCast,mul_comm b]
      exact Nat.mul_le_mul (by omega) (by omega)
    · rw [Int.natAbs_natCast,mul_right_comm]
      exact Nat.mul_le_mul_left _ (by omega)
    · simp

#print axioms even_three
#print axioms two_sites
end Tier0.Pasten
