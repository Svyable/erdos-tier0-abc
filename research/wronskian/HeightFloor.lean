import PrimeSpacing

set_option autoImplicit false
set_option warningAsError true

namespace Tier0.Pasten
open Real Finset

variable {ψ : ℕ → ℤ} {b m p : ℕ}

/-- Repetitions are paid for at the prime-power coordinate, even when all primes
on b are allowed. Only the local condition p ∤ m is needed. -/
theorem repetition_cost {q : ℕ} (hq : q.Prime) (hm : 0 < m) (hb : 0 < b)
    (hs : 1+b = q^m) (ha : AdditiveAt ψ 1 b (q^m)) (hw : wr ψ 1 b ≠ 0)
    (hp : p ∈ b.primeFactors) (hpm : ¬ p ∣ m) :
    b.factorization p ≤ 1 + (ψ q).natAbs.factorization p ∧
    1 + (ψ q).natAbs.factorization p ≤ (ψ q).natAbs := by
  have hu := Int.natAbs_pos.mpr (coordinate_lower hq hm hb hs ha hw).1
  have hden : den ψ b ∣ rad b :=
    prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ b.primeFactors)
  have hd : b ∣ rad b * (m*(ψ q).natAbs) := by
    exact (coordinate_gcd hq hm hb hs ha).symm.dvd.trans
      (Nat.mul_dvd_mul hden (Nat.gcd_dvd_right _ _))
  have hf := (Nat.factorization_le_iff_dvd hb.ne'
    (Nat.mul_pos rad_pos (Nat.mul_pos hm hu)).ne').mpr hd p
  rw [Nat.factorization_mul rad_ne_zero (Nat.mul_pos hm hu).ne',
      Nat.factorization_mul hm.ne' hu.ne',Finsupp.add_apply,Finsupp.add_apply,
      rad_factorization_apply,if_pos hp,Nat.factorization_eq_zero_of_not_dvd hpm,zero_add] at hf
  refine ⟨hf,?_⟩
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpow := (hpr.pow_dvd_iff_le_factorization hu.ne').mpr (le_refl ((ψ q).natAbs.factorization p))
  have hl := (Nat.lt_two_pow_self (n:=(ψ q).natAbs.factorization p)).trans_le
    ((Nat.pow_le_pow_left hpr.two_le _).trans (Nat.le_of_dvd hu hpow))
  omega

/-- Primes with zero coordinate can be deleted. All others, including
coordinates that vanish only modulo p, are retained. -/
noncomputable def used (ψ : ℕ → ℤ) (b : ℕ) : Finset ℕ :=
  b.primeFactors.filter (fun p => ψ p ≠ 0)

/-- A weighted obstruction with no restriction on support. -/
theorem reciprocal_floor {r : ℕ} (hr : 0 < r) (hm : 0 < m)
    (hcop : ∀ p ∈ used ψ b, ¬ p ∣ m)
    (hs : 1+b = 2^m) (ha : AdditiveAt ψ 1 b (2^m)) (hw : wr ψ 1 b ≠ 0) :
    ((m:ℝ)*r) < ∑ p ∈ used ψ b, (ψ p).natAbs * ((↑(2*r : ℕ):ℝ)/p) := by
  have hbig : 1 < 2^m := one_lt_pow₀ (by decide) hm.ne'
  have hb : 0 < b := by omega
  have hu := Int.natAbs_pos.mpr (coordinate_lower Nat.prime_two hm hb hs ha hw).1
  have hsum : (2^m/2)*(m*(ψ 2).natAbs) ≤
      ∑ p ∈ used ψ b, (b/p)*(b.factorization p*(ψ p).natAbs) := by
    have hv := Int.natAbs_sum_le b.primeFactors
      (fun p => ((b/p : ℕ):ℤ) * coeff ψ b p)
    change (deriv ψ b).natAbs ≤ _ at hv
    rw [coordinate_eval Nat.prime_two hm ha] at hv
    simp only [coeff,Int.natAbs_mul,Int.natAbs_natCast] at hv
    apply hv.trans
    exact (sum_subset (f:=fun p => (b/p)*(b.factorization p*(ψ p).natAbs))
      (filter_subset (fun p => ψ p ≠ 0) b.primeFactors) (by
      intro p hp hnot
      have hz : ψ p = 0 := by
        by_contra hne
        exact hnot (mem_filter.mpr ⟨hp,hne⟩)
      simp [hz])).symm.le
  have hmul : 2*(2^m/2) = 1+b := by
    rw [hs]
    exact Nat.mul_div_cancel' ((dvd_refl (2:ℕ)).pow hm.ne')
  have hscale : (b:ℝ) * (ψ 2).natAbs * ((m:ℝ)*r) <
      (↑(2*r:ℕ):ℝ) * (↑(2^m/2:ℕ):ℝ) * (m*(ψ 2).natAbs) := by
    have he : (2:ℝ) * (↑(2^m/2:ℕ):ℝ) = 1+b := by exact_mod_cast hmul
    have hpos : 0 < ((m:ℝ)*r) * (ψ 2).natAbs := by positivity
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_right_comm (2:ℝ),he]
    linarith only [hpos]
  have hreal : (↑(2^m/2:ℕ):ℝ) * (m*(ψ 2).natAbs) ≤
      ∑ p ∈ used ψ b, (↑(b/p:ℕ):ℝ) * (b.factorization p * (ψ p).natAbs : ℝ) := by
    exact_mod_cast hsum
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (b:ℝ) * (ψ 2).natAbs by positivity)
  apply hscale.trans_le
  rw [mul_assoc]
  apply (mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ (↑(2*r:ℕ):ℝ))).trans
  rw [mul_sum,mul_sum]
  apply sum_le_sum
  intro p hp
  have hp' := (mem_filter.mp hp).1
  have hpr := Nat.prime_of_mem_primeFactors hp'
  have hpm := hcop p hp
  obtain ⟨hv,hu'⟩ := repetition_cost Nat.prime_two hm hb hs ha hw hp' hpm
  have hrep : (b.factorization p:ℝ) ≤ (ψ 2).natAbs := by exact_mod_cast hv.trans hu'
  have hdiv : (↑(b/p:ℕ):ℝ) * p = b := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp')
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hpr.pos
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hrep (by positivity : 0 ≤ ((ψ p).natAbs:ℝ)))
    (by positivity : 0 ≤ (↑(b/p:ℕ):ℝ))) (by positivity : 0 ≤ (↑(2*r:ℕ):ℝ))).trans
  rw [← mul_div_assoc,← mul_div_assoc,le_div_iff₀ hp0]
  calc
    _ = ((↑(b/p:ℕ):ℝ)*p) * (ψ 2).natAbs * ((ψ p).natAbs * (↑(2*r:ℕ):ℝ)) := by ring
    _ ≤ _ := by rw [hdiv]

/-- If m is any positive power of an odd prime r, every additive derivative
with nonzero Wronskian has a large coefficient on the b side alone. -/
theorem unrestricted_height {r k : ℕ} (hr : r.Prime) (hr2 : 2 < r) (hm : m = r^k)
    (hs : 1+b = 2^m) (ha : AdditiveAt ψ 1 b (2^m)) (hw : wr ψ 1 b ≠ 0)
    {H : ℝ} (hH : 0 ≤ H) (hbound : ∀ p ∈ used ψ b, ((ψ p).natAbs:ℝ) ≤ H) :
    (m:ℝ)*r < H*(1+log (used ψ b).card) ∧ (m:ℝ)*r < H*(1+log m) := by
  have hm0 : 0 < m := hm.symm ▸ pow_pos hr.pos k
  have hpr (p) (hp : p ∈ used ψ b) := (mem_filter.mp hp).1
  have hstride (p) (hp : p ∈ used ψ b) : 2*r ∣ p-1 ∧ ¬ p ∣ m := by
    rw [hm]
    exact mersenne_stride hr hr2 (hm ▸ hs) (hpr p hp)
  have hrec := reciprocal_floor hr.pos hm0 (fun p hp => (hstride p hp).2) hs ha hw
  have hsum := (stride_sum (d:=2*r) (used ψ b)
    (fun p hp => ⟨(Nat.prime_of_mem_primeFactors (hpr p hp)).one_lt,(hstride p hp).1⟩)).2
  have hfirst : (m:ℝ)*r < H*(1+log (used ψ b).card) := by
    refine hrec.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_left hsum hH))
    rw [mul_sum]
    exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hbound p hp) (by positivity)
  refine ⟨hfirst,hfirst.trans_le (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) hH)⟩
  have hb : 0 < b := by
    have : 1 < 2^m := one_lt_pow₀ (by decide) hm0.ne'
    omega
  have hcard : (used ψ b).card < m := by
    apply (Nat.pow_lt_pow_iff_right (show 1 < (2:ℕ) by decide)).mp
    calc
      2^(used ψ b).card = ∏ _p ∈ used ψ b, (2:ℕ) := by simp
      _ ≤ ∏ p ∈ used ψ b, p := prod_le_prod (fun _ _ => Nat.zero_le _)
          (fun p hp => (Nat.prime_of_mem_primeFactors (hpr p hp)).two_le)
      _ ≤ b := Nat.le_of_dvd hb ((prod_dvd_prod_of_subset _ _ (fun p => p)
          (show used ψ b ⊆ b.primeFactors from fun _ hp => hpr _ hp)).trans
          (Nat.prod_primeFactors_dvd b))
      _ < 2^m := by omega
  by_cases hz : (used ψ b).card = 0
  · rw [hz,Nat.cast_zero,log_zero]
    exact log_natCast_nonneg m
  exact log_le_log (by positivity) (by exact_mod_cast hcard.le)

/-- In particular, for an odd prime exponent the numerator is quadratic. -/
theorem prime_height (hm : m.Prime) (hm2 : 2 < m)
    (hs : 1+b = 2^m) (ha : AdditiveAt ψ 1 b (2^m)) (hw : wr ψ 1 b ≠ 0) :
    ∃ p ∈ used ψ b, (m:ℝ)^2 < (ψ p).natAbs * (1+log m) := by
  have hd : 0 < 1 + log m := by linarith [log_natCast_nonneg m]
  by_contra! h
  have hu := (unrestricted_height hm hm2 (pow_one m).symm hs ha hw
    (H:=(m:ℝ)^2/(1+log m)) (by positivity) (fun p hp => (le_div_iff₀ hd).mpr (h p hp))).2
  rw [div_mul_cancel₀ _ hd.ne',pow_two] at hu
  exact lt_irrefl _ hu

#print axioms repetition_cost
#print axioms reciprocal_floor
#print axioms unrestricted_height
#print axioms prime_height
end Tier0.Pasten
