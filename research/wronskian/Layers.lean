import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Totient
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.FermatRows
open Finset Real

/-- For x^n-1 each prime-power layer p^(i+1) contributes log p to
exactly one bin, indexed by the order of x modulo that prime power. -/
noncomputable def layer (x n d : ℕ) : ℝ :=
  ∑ p ∈ (x^n-1).primeFactors, ∑ i ∈ range ((x^n-1).factorization p),
    if orderOf (x : ZMod (p^(i+1))) = d then log p else 0

theorem pow_gt {x n : ℕ} (hx : 1<x) (hn : 0<n) : 1<x^n :=
  one_lt_pow₀ hx hn.ne'

theorem layer_order {x m p i : ℕ} (hx : 1<x) (hm : 0<m) (hp : p.Prime) :
    orderOf (x : ZMod (p^(i+1))) ∈ m.divisors ↔ i < (x^m-1).factorization p := by
  have hl := pow_gt hx hm
  rw [Nat.mem_divisors, and_iff_left hm.ne', orderOf_dvd_iff_pow_eq_one,
      show i < (x^m-1).factorization p ↔ i+1 ≤ (x^m-1).factorization p from Iff.rfl,
      ← hp.pow_dvd_iff_le_factorization (by omega), ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub hl.le, Nat.cast_pow, Nat.cast_one, sub_eq_zero]

theorem log_factorization {t : ℕ} (ht : t ≠ 0) :
    log t = ∑ p ∈ t.primeFactors, ((t.factorization p:ℕ):ℝ) * log p := by
  have he := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization ht)
  simp only [Nat.cast_prod, Nat.cast_pow] at he
  conv_lhs => rw [he, Real.log_prod (by
    intro p hp
    have := Nat.pos_of_mem_primeFactors hp
    positivity)]
  simp only [Real.log_pow]

theorem layer_total {x n m : ℕ} (hx : 1<x) (hn : 0<n) (hm : m ∈ n.divisors) :
    ∑ d ∈ m.divisors, layer x n d = log (↑(x^m-1 : ℕ) : ℝ) := by
  have hmp := Nat.pos_of_mem_divisors hm
  have hm0 : x^m-1 ≠ 0 := by have := pow_gt hx hmp; omega
  have hn0 : x^n-1 ≠ 0 := by have := pow_gt hx hn; omega
  have hd : x^m-1 ∣ x^n-1 := by
    obtain ⟨k,hk⟩ := Nat.dvd_of_mem_divisors hm
    simpa only [hk, pow_mul,one_pow] using Nat.sub_dvd_pow_sub_pow (x^m) 1 k
  rw [log_factorization hm0]
  unfold layer
  rw [sum_comm]
  have extn := sum_subset (Nat.primeFactors_mono hd hn0)
    (f:=fun p => ((x^m-1).factorization p : ℝ) * log p) (by
      intro p hp hnot
      have hnd : ¬ p ∣ x^m-1 := fun h =>
        hnot (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,h,hm0⟩)
      rw [Nat.factorization_eq_zero_of_not_dvd hnd, Nat.cast_zero, zero_mul])
  rw [extn]
  apply sum_congr rfl
  intro p hp
  have he := (Nat.factorization_le_iff_dvd hm0 hn0).mpr hd p
  rw [sum_comm]
  simp_rw [sum_ite_eq, layer_order hx hmp (Nat.prime_of_mem_primeFactors hp)]
  rw [← sum_filter, show (range ((x^n-1).factorization p)).filter
    (fun i => i < (x^m-1).factorization p) = range ((x^m-1).factorization p) from by
      ext i; simp only [mem_filter,mem_range]; omega, sum_const, card_range, nsmul_eq_mul]

theorem log_le_layer {x n p : ℕ} (hp : p ∈ (x^n-1).primeFactors) :
    log p ≤ layer x n (orderOf (x : ZMod (p^(0+1)))) := by
  unfold layer
  refine le_trans ?_ (single_le_sum (f:=fun q => ∑ i ∈ range ((x^n-1).factorization q),
    if orderOf (x : ZMod (q^(i+1))) = orderOf (x : ZMod (p^(0+1))) then log q else 0)
    (fun q _ => sum_nonneg (fun i _ => by split; exacts [log_natCast_nonneg _, le_rfl])) hp)
  have hi : 0 ∈ range ((x^n-1).factorization p) := by
    rw [mem_range]
    exact (Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization
      (Nat.mem_primeFactors.mp hp).2.2 |>.mp (by simpa using Nat.dvd_of_mem_primeFactors hp)
  refine le_trans ?_ (single_le_sum (f:=fun i =>
    if orderOf (x : ZMod (p^(i+1))) = orderOf (x : ZMod (p^(0+1))) then log p else 0)
    (fun i _ => by split; exacts [log_natCast_nonneg _, le_rfl]) hi)
  rw [if_pos rfl]

#print axioms layer_order
#print axioms log_factorization
#print axioms layer_total
#print axioms log_le_layer
end Tier0.FermatRows
