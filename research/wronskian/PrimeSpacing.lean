import CoordinateBudget

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.Pasten
open Real Finset

/-- The order argument uses the unit group even though the input is a natural number. -/
theorem mersenne_stride {r k b p : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hs : 1+b = 2^(r^k)) (hp : p ∈ b.primeFactors) :
    2*r ∣ p-1 ∧ ¬ p ∣ r^k := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have : NeZero p := ⟨hpr.ne_zero⟩
  have : Fact (1 < p) := ⟨hpr.one_lt⟩
  have hz := (ZMod.natCast_eq_zero_iff b p).mpr (Nat.dvd_of_mem_primeFactors hp)
  have he := congrArg (Nat.cast : ℕ → ZMod p) hs.symm
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,hz,add_zero] at he
  have hd := orderOf_dvd_iff_pow_eq_one.mpr he
  have ho : orderOf (2 : ZMod p) ≠ 1 := by
    intro h
    have hu := orderOf_eq_one_iff.mp h
    have h1 : (1 : ZMod p) = 0 := by
      apply add_left_cancel (a := (1:ZMod p))
      rw [one_add_one_eq_two,add_zero,hu]
    exact one_ne_zero h1
  have hf : IsOfFinOrder (2 : ZMod p) :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨r^k,pow_pos hr.pos _,he⟩
  have hrord : r ∣ orderOf (2 : ZMod p) := by
    obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow hr).mp hd
    have hj0 : j ≠ 0 := fun h => ho (by rw [hj,h,pow_zero])
    rw [hj]
    exact (dvd_refl r).pow hj0
  have hdiv : r ∣ p-1 := by
    apply hrord.trans
    rw [← Nat.totient_prime hpr, ← ZMod.card_units_eq_totient]
    change orderOf (hf.unit : ZMod p) ∣ _
    rw [orderOf_units]
    exact orderOf_dvd_card
  have hgt := Nat.le_of_dvd (by have := hpr.one_lt; omega : 0 < p-1) hdiv
  have ht := Nat.totient_even (n:=p) (by omega)
  rw [Nat.totient_prime hpr,even_iff_two_dvd] at ht
  refine ⟨((Nat.coprime_primes Nat.prime_two hr).mpr hr2.ne).mul_dvd_of_dvd_of_dvd ht hdiv,?_⟩
  intro h
  have := Nat.le_of_dvd hr.pos (hpr.dvd_of_dvd_pow h)
  omega

/-- A reciprocal bound for any finite collection in the progression 1 mod d above 1. -/
theorem stride_sum {d : ℕ} (s : Finset ℕ)
    (hs : ∀ p ∈ s, 1 < p ∧ d ∣ p-1) :
    (∀ q ∈ s, (∀ p ∈ s, p ≤ q) → s.card*d < q) ∧
    (∑ p ∈ s, (d:ℝ)/p) ≤ 1 + log s.card := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert q s hq ih =>
    have hnot : q ∉ s := fun h => (hq q h).false
    obtain ⟨hq1,hd⟩ := hs q (mem_insert_self _ _)
    have hold (p) (hp : p ∈ s) := hs p (mem_insert_of_mem hp)
    obtain ⟨hprev,hsum⟩ := ih hold
    have bound : (s.card+1)*d < q := by
      rw [Nat.succ_mul]
      rcases s.eq_empty_or_nonempty with rfl|hne
      · have := Nat.le_of_dvd (by omega : 0 < q-1) hd
        simp only [card_empty,zero_mul,zero_add]
        omega
      · let p := s.max' hne
        have hp : p ∈ s := max'_mem s hne
        have hlt := hq p hp
        have hle := hprev p hp (fun _ h => le_max' _ _ h)
        obtain ⟨hp1,hpd⟩ := hold p hp
        have hdiff : d ∣ q-p := by
          rw [show q-p = (q-1)-(p-1) by omega]
          exact Nat.dvd_sub hd hpd
        have := Nat.le_of_dvd (by omega : 0 < q-p) hdiff
        omega
    rw [card_insert_of_notMem hnot, sum_insert hnot, Nat.cast_add, Nat.cast_one]
    refine ⟨fun r _ hr => bound.trans_le (hr q (mem_insert_self _ _)),?_⟩
    have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0<q by omega)
    have hb : ((s.card:ℝ)+1)*d < q := by exact_mod_cast bound
    have hfrac : (d:ℝ)/q ≤ 1/((s.card:ℝ)+1) := by
      rw [div_le_div_iff₀ hq0 (by positivity),one_mul,mul_comm]
      exact hb.le
    rcases s.eq_empty_or_nonempty with rfl|hne
    · simpa using hfrac
    have hx : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hne
    have hl := Real.log_le_sub_one_of_pos (show 0 < (s.card:ℝ)/(s.card+1) by positivity)
    rw [log_div hx.ne' (by positivity)] at hl
    have he : (s.card:ℝ)/(s.card+1) + 1/(s.card+1) = 1 := by
      rw [← add_div,div_self (by positivity)]
    linarith only [hl,he,hsum,hfrac]

#print axioms mersenne_stride
#print axioms stride_sum
end Tier0.Pasten
