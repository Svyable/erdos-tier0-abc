import RadicalSaving
import PastenGrowth

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten
open Real

theorem cube_threshold (D : ℕ) (hd : 0 < D) :
    ∃ Z : ℕ, 0 < Z ∧ Z^3 ≤ D ∧ log D ≤ 3*(log Z + log 2) := by
  let x := exp (log D / 3)
  let Z := ⌊x⌋₊
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (by have := log_natCast_nonneg D; linarith)
  have hz : 0 < Z := Nat.floor_pos.mpr hx
  have hl : (Z:ℝ) ≤ x := Nat.floor_le (by linarith)
  have hu : x ≤ (Z:ℝ)*2 := by
    have hh : x < (Z:ℝ)+1 := Nat.lt_floor_add_one _
    have h1 : (1:ℝ) ≤ Z := by exact_mod_cast hz
    linarith
  have he : log x = log D / 3 := log_exp _
  refine ⟨Z,hz,?_,?_⟩
  · suffices h : (Z:ℝ)^3 ≤ D by exact_mod_cast h
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    rw [log_pow]
    norm_num
    linarith only [he,log_le_log (by positivity) hl]
  · have h := log_le_log (by unfold x; positivity) hu
    rw [log_mul (by positivity) (by norm_num)] at h
    linarith

def SmallAt (m b : ℕ) (η : ℝ) : Prop :=
  ∃ ψ : ℕ → ℤ, AdditiveAt ψ 1 b (2^m) ∧ wr ψ 1 b ≠ 0 ∧
    ∀ p, ((ψ p).natAbs:ℝ) ≤ ((2^m:ℕ):ℝ)^(1-η)

/-- The exponent m can be arbitrarily composite.
The threshold depends on δ alone. -/
theorem power_of_den {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ b : ℕ, 1+b = 2^m → 1 < b.primeFactors.card →
      ((2^m:ℕ):ℝ)^δ ≤ den 1 b → SmallAt m b (δ/6) := by
  obtain ⟨N,hN⟩ := absorb (δ*log 2/12) ((log 3+log 2)/2)
    (by have := log_pos (by norm_num : (1:ℝ)<2); positivity)
  refine ⟨N,fun m hm b hs hc hd => ?_⟩
  obtain ⟨hm0,hlog⟩ := hN m hm
  have hb : 0 < b := by
    have : 1 < 2^m := one_lt_pow₀ (by decide) hm0.ne'
    omega
  have hd0 := Nat.pos_of_dvd_of_pos (den_dvd 1 b) hb
  have hdb := Nat.le_of_dvd hb (den_dvd 1 b)
  obtain ⟨Z,hz,hz3,hzlog⟩ := cube_threshold _ hd0
  have hz2 := (Nat.pow_le_pow_right hz (by decide : 2 ≤ 3)).trans hz3
  have hpow := log_le_log (by positivity) hd
  rw [log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow] at hpow
  have hmz : m ≤ Z := by
    have h3 := log_pos (by norm_num : (1:ℝ)<3)
    have h2 := log_pos (by norm_num : (1:ℝ)<2)
    have h0 := log_natCast_nonneg m
    suffices h : (m:ℝ) ≤ Z by exact_mod_cast h
    apply (log_le_log_iff (by positivity) (by positivity)).mp
    linarith only [hlog,hpow,hzlog,h3,h2,h0]
  obtain ⟨ψ,ha,hw,hψ⟩ := saving_two_factors hm0 hs (hz3.trans hdb) hc hz2 hmz
  refine ⟨ψ,ha,hw,fun p => ?_⟩
  by_cases hp : (ψ p).natAbs = 0
  · rw [hp,Nat.cast_zero]
    positivity
  have hu : ((ψ p).natAbs:ℝ)*Z ≤ 3*(m:ℝ)^2*2^m := by
    exact_mod_cast (hψ p).trans (Nat.mul_le_mul_left _ (show b ≤ 2^m by omega))
  have hl := log_le_log (by positivity) hu
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_pow] at hl
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow]
  norm_num only [Nat.cast_ofNat] at hl
  linarith only [hlog,hl,hpow,hzlog]

theorem den_of_power {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ b : ℕ, 1+b = 2^m → SmallAt m b η →
      ((2^m:ℕ):ℝ)^(η/2) ≤ den 1 b := by
  obtain ⟨N,hN⟩ := absorb (η*log 2/2) (log 2)
    (by have := log_pos (by norm_num : (1:ℝ)<2); positivity)
  refine ⟨N,fun m hm b hs h => ?_⟩
  obtain ⟨hm0,hlog⟩ := hN m hm
  have hb : 0 < b := by
    have : 1 < 2^m := one_lt_pow₀ (by decide) hm0.ne'
    omega
  obtain ⟨ψ,ha,hw,hu⟩ := h
  obtain ⟨h2,hl⟩ := coordinate_lower Nat.prime_two hm0 hb hs ha hw
  have hd := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (den_dvd 1 b) hb) (den_max ψ b)
  have hbound : (2:ℝ)^m ≤ 2*((den 1 b:ℝ)*(m*(ψ 2).natAbs)) := by
    exact_mod_cast (show 2^m ≤ 2*b by omega).trans
      (Nat.mul_le_mul_left 2 (hl.trans (Nat.mul_le_mul_right _ hd)))
  have hpos := Int.natAbs_pos.mpr h2
  have hd0 := Nat.pos_of_dvd_of_pos (den_dvd 1 b) hb
  have hlo := log_le_log (by positivity) hbound
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at hlo
  have hup := log_le_log (by positivity) (hu 2)
  rw [log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow] at hup
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow]
  linarith only [hup,hlog,hlo]

open Finset

/-- Fixed cutoff K. Every lost prime p ≥ K occurs at least K times in b. -/
theorem inactive_loss {b : ℕ} (hb : 0 < b) (K : ℕ) :
    (K:ℝ)*log (rad b) ≤ K*log (den 1 b) + log b + K*∑ p ∈ range K, log p := by
  have hpos (p : ℕ) (hp : p ∈ b.primeFactors) : (p:ℝ) ≠ 0 := by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  rw [rad,den,Nat.cast_prod,Nat.cast_prod,log_prod hpos,
      log_prod (fun p (hp : p ∈ active 1 b) => hpos p (mem_filter.mp hp).1)]
  conv_rhs => lhs; rhs; rw [FermatRows.log_factorization hb.ne']
  have hsub : (∑ p ∈ b.primeFactors.filter (fun p => p < K), log p) ≤ ∑ p ∈ range K, log p :=
    sum_le_sum_of_subset_of_nonneg (fun p hp => mem_range.mpr (mem_filter.mp hp).2)
      (fun p _ _ => log_natCast_nonneg p)
  apply le_trans _ (add_le_add_right (mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg K)) _)
  unfold active
  rw [sum_filter,sum_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  have hlog := log_natCast_nonneg p
  have hn : 0 ≤ (b.factorization p:ℝ) * log p := by positivity
  by_cases h : (p:ℤ) ∣ coeff 1 b p
  · rw [if_neg (not_not.mpr h),mul_zero,zero_add]
    by_cases hlt : p < K
    · rw [if_pos hlt]
      exact le_add_of_nonneg_left hn
    rw [if_neg hlt,mul_zero,add_zero]
    simp only [coeff,Pi.one_apply,mul_one,Int.natCast_dvd_natCast] at h
    have he : 0 < b.factorization p :=
      ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hb.ne').mp
        (by simpa using Nat.dvd_of_mem_primeFactors hp)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      ((le_of_not_gt hlt).trans (Nat.le_of_dvd he h))) hlog
  · rw [if_pos h]
    exact (le_add_of_nonneg_right hn).trans (le_add_of_nonneg_right
      (mul_nonneg (Nat.cast_nonneg _) (by split <;> positivity)))

/-- Uniform over all b below 2^m, independent of the choice of derivative. -/
theorem den_of_radical {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ b : ℕ, 0 < b → b ≤ 2^m →
      ((2^m:ℕ):ℝ)^δ ≤ rad b → ((2^m:ℕ):ℝ)^(δ/2) ≤ den 1 b := by
  obtain ⟨K,hK⟩ := exists_nat_gt (4/δ)
  have h4 := (div_lt_iff₀ hδ).mp hK
  have hk : 0 < (K:ℝ) := lt_trans (by positivity) hK
  have h2 := log_pos (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := absorb (log 2) (K*∑ p ∈ range K, log p) h2
  refine ⟨N,fun m hm b hb hbm hr => ?_⟩
  obtain ⟨hm0,hlog⟩ := hN m hm
  have hd0 := Nat.pos_of_dvd_of_pos (den_dvd 1 b) hb
  have hrad := log_le_log (by positivity) hr
  rw [log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow] at hrad
  have hbl := log_le_log (show 0 < (b:ℝ) by positivity) (Nat.cast_le (α:=ℝ) |>.mpr hbm)
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hbl
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_rpow (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow]
  apply le_of_mul_le_mul_left _ hk
  have hgain := mul_le_mul_of_nonneg_right h4.le (show 0 ≤ (m:ℝ)*log 2 by positivity)
  have hlow := mul_le_mul_of_nonneg_left hrad hk.le
  linarith only [hgain,hlow,inactive_loss hb K,hbl,hlog,log_natCast_nonneg m]

/-- Pointwise transfers with thresholds depending only on the input exponent. -/
theorem mersenne_transfer {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ b : ℕ, 1+b = 2^m → ¬ b.Prime →
      (((2^m:ℕ):ℝ)^δ ≤ rad b → SmallAt m b (δ/12)) ∧
      (SmallAt m b δ → ((2^m:ℕ):ℝ)^(δ/2) ≤ rad b) := by
  obtain ⟨A,hA⟩ := den_of_radical hδ
  obtain ⟨B,hB⟩ := power_of_den (half_pos hδ)
  obtain ⟨C,hC⟩ := den_of_power hδ
  refine ⟨A+B+C+2,fun m hm b hs hc => ?_⟩
  have hm2 : 2 ≤ m := by omega
  have hb : 0 < b := by
    have : 1 < 2^m := one_lt_pow₀ (by decide) (by omega)
    omega
  constructor
  · intro hr
    rw [show δ/12 = δ/2/6 by ring]
    exact hB m (by omega) b hs (mersenne_composite hm2 hs hc)
      (hA m (by omega) b hb (by omega) hr)
  · intro h
    apply (hC m (by omega) b hs h).trans
    have hd : den 1 b ∣ rad b := prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ _)
    exact Nat.cast_le.mpr (Nat.le_of_dvd rad_pos hd)

/-- F may restrict the exponents arbitrarily. Neither exponent may depend on m. -/
theorem mersenne_iff (F : ℕ → Prop) :
    (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ≥ N, F m → ∀ b : ℕ, 1+b = 2^m →
        ¬ b.Prime → ((2^m:ℕ):ℝ)^δ ≤ rad b) ↔
    (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ m ≥ N, F m → ∀ b : ℕ, 1+b = 2^m →
        ¬ b.Prime → SmallAt m b η) := by
  constructor
  · rintro ⟨δ,hδ,N,hN⟩
    obtain ⟨M,hM⟩ := mersenne_transfer hδ
    exact ⟨δ/12,by positivity,N+M,fun m hm hf b hs hn =>
      (hM m (by omega) b hs hn).1 (hN m (by omega) hf b hs hn)⟩
  · rintro ⟨η,hη,N,hN⟩
    obtain ⟨M,hM⟩ := mersenne_transfer hη
    exact ⟨η/2,by positivity,N+M,fun m hm hf b hs hn =>
      (hM m (by omega) b hs hn).2 (hN m (by omega) hf b hs hn)⟩

/-- Prime b forces the exceptional height m·2^(m-1), even though its
radical is maximal. This is why the derivative side excludes prime b. -/
theorem prime_exception {m b : ℕ} {ψ : ℕ → ℤ} (hm : 0 < m) (hb : b.Prime)
    (ha : AdditiveAt ψ 1 b (2^m)) (hw : wr ψ 1 b ≠ 0) :
    (2^m/2)*m ≤ (ψ b).natAbs := by
  have h := coordinate_eval Nat.prime_two hm ha
  have hne : ψ 2 ≠ 0 := by
    intro hz
    rw [wr_one,h,hz,mul_zero,mul_zero] at hw
    exact hw rfl
  have he : deriv ψ b = ψ b := by
    rw [deriv,hb.primeFactors,sum_singleton,coeff,hb.factorization_self,Nat.div_self hb.pos]
    simp
  rw [he] at h
  rw [h,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,← mul_assoc]
  exact Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr hne)

/-- The radical side can include every exponent, including prime Mersenne numbers. -/
theorem all_exponents_iff :
    (∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ≥ N, ((2^m:ℕ):ℝ)^δ ≤ rad (2^m-1)) ↔
    (∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ m ≥ N,
      ¬ (2^m-1 : ℕ).Prime → SmallAt m (2^m-1) η) := by
  have step := mersenne_iff (fun _ => True)
  constructor
  · rintro ⟨δ,hδ,N,h⟩
    have hr : ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ m ≥ N, True → ∀ b : ℕ, 1+b = 2^m →
        ¬ b.Prime → ((2^m:ℕ):ℝ)^δ ≤ rad b :=
      ⟨δ,hδ,N,fun m hm _ b hs _ => by rw [show b = 2^m-1 by omega];exact h m hm⟩
    obtain ⟨η,hη,M,hu⟩ := step.mp hr
    exact ⟨η,hη,M,fun m hm => hu m hm trivial _ (by have : 0 < (2:ℕ)^m := pow_pos (by decide) m; omega)⟩
  · rintro ⟨η,hη,N,h⟩
    have hu : ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ m ≥ N, True → ∀ b : ℕ, 1+b = 2^m →
        ¬ b.Prime → SmallAt m b η :=
      ⟨η,hη,N,fun m hm _ b hs => by rw [show b = 2^m-1 by omega];exact h m hm⟩
    obtain ⟨δ,hδ,M,hr⟩ := step.mpr hu
    refine ⟨min δ (1/2),lt_min hδ (by norm_num),M+2,fun m hm => ?_⟩
    have hfour : 4 ≤ (2:ℕ)^m := Nat.pow_le_pow_right (by decide : (0:ℕ)<2) (by omega : 2 ≤ m)
    have hbase : (1:ℝ) ≤ ((2^m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (2:ℕ)^m by omega)
    by_cases hp : (2^m-1:ℕ).Prime
    · rw [rad,hp.primeFactors,Finset.prod_singleton]
      apply (Real.rpow_le_rpow_of_exponent_le hbase (min_le_right δ _)).trans
      rw [← Real.sqrt_eq_rpow,Real.sqrt_le_iff]
      refine ⟨by positivity,?_⟩
      suffices hh : (2:ℕ)^m ≤ (2^m-1)^2 by exact_mod_cast hh
      have hprod := Nat.mul_le_mul_left (2^m-1) (show 2 ≤ (2:ℕ)^m-1 by omega)
      rw [pow_two]
      omega
    · exact (Real.rpow_le_rpow_of_exponent_le hbase (min_le_left δ _)).trans
        (hr m (by omega) trivial _ (by omega) hp)

#print axioms prime_exception
#print axioms all_exponents_iff
#print axioms cube_threshold
#print axioms power_of_den
#print axioms den_of_power
#print axioms inactive_loss
#print axioms den_of_radical
#print axioms mersenne_transfer
#print axioms mersenne_iff
end Tier0.Pasten
