import RadicalLift

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten
open Finset

variable {b m Z p q : ℕ}

/-- If one prime is too large for the residue lift, write b = p t.
A second prime q divides t. Only three coordinates are needed. -/
theorem large_prime_lift (hm : 0 < m) (hs : 1+b = 2^m)
    (hz : Z^3 ≤ b) (hp : p ∈ b.primeFactors) (hbig : b < p*Z)
    (hq : q ∈ b.primeFactors) (hne : p ≠ q) : HasSaving b m Z := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hqr := Nat.prime_of_mem_primeFactors hq
  have hb := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨t,ht⟩ := Nat.dvd_of_mem_primeFactors hp
  have htpos : 0 < t := Nat.pos_of_dvd_of_pos (ht.symm ▸ dvd_mul_left t p) hb
  have htZ : t < Z := Nat.lt_of_mul_lt_mul_left (ht ▸ hbig)
  have htp : t < p := by
    have hl : t*t < Z^3 := by
      calc
        t*t = t^2 := (pow_two _).symm
        _ < Z^2 := Nat.pow_lt_pow_left htZ (by decide)
        _ ≤ Z^3 := Nat.pow_le_pow_right (by omega) (by decide)
    apply Nat.lt_of_mul_lt_mul_right
    exact hl.trans_le (hz.trans ht.le)
  have hqt : q ∣ t :=
    ((Nat.coprime_primes hqr hpr).mpr hne.symm).dvd_of_dvd_mul_left (ht ▸ Nat.dvd_of_mem_primeFactors hq)
  have hqle := Nat.le_of_dvd htpos hqt
  have hep : b.factorization p = 1 := by
    rw [ht,Nat.factorization_mul hpr.ne_zero htpos.ne',Finsupp.add_apply,hpr.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt htpos htp),add_zero]
  let e := b.factorization q
  have he : 0 < e ∧ e < m := small_exponent hs hq
  have h2 : 2 ∣ 2^m := (dvd_refl _).pow hm.ne'
  have hn (i) (hi : i ∈ b.primeFactors) : i ≠ 2 := by
    rintro rfl
    have := Nat.dvd_of_mem_primeFactors hi
    omega
  let ψ : ℕ → ℤ := fun i => if i=2 then ((2*t*e:ℕ):ℤ)
    else if i=p then ((e*m:ℕ):ℤ) else if i=q then ((m*t*q:ℕ):ℤ) else 0
  have hψ : ψ 2 = ((2*t*e:ℕ):ℤ) := if_pos rfl
  have ha : AdditiveAt ψ 1 b (2^m) := by
    rw [AdditiveAt,deriv_one,zero_add,power_eval Nat.prime_two hm,hψ]
    have hpv : ψ p = ((e*m:ℕ):ℤ) := by simp [ψ,hn p hp]
    have hqv : ψ q = ((m*t*q:ℕ):ℤ) := by simp [ψ,hn q hq,hne.symm]
    have hdiv : ((b/q:ℕ):ℤ)*q = b := by exact_mod_cast Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)
    have ht' : b/p = t := by rw [ht,Nat.mul_div_cancel_left _ hpr.pos]
    have hh : 2*((2^m/2:ℕ):ℤ) = 1+(b:ℤ) := by
      exact_mod_cast (Nat.mul_div_cancel' h2).trans hs.symm
    unfold deriv
    rw [← sum_erase_add _ _ hp,sum_eq_single_of_mem q (mem_erase.mpr ⟨hne.symm,hq⟩)]
    · rw [coeff,coeff,hqv,hpv,hep,ht']
      simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
      unfold e
      linear_combination (b.factorization q * (m:ℤ) * t) * hdiv -
        (b.factorization q * (m:ℤ) * t) * hh
    · intro i hi hiq
      obtain ⟨hip,hi'⟩ := mem_erase.mp hi
      simp [coeff,ψ,hn i hi',hip,hiq]
  refine ⟨ψ,ha,?_,?_⟩
  · rw [wr_one,coordinate_eval Nat.prime_two hm ha,hψ]
    have : 0 < 2^m/2 := Nat.div_pos (Nat.le_of_dvd (by positivity) h2) (by decide)
    have := he.1
    positivity
  intro i
  have hsmall : (ψ i).natAbs ≤ 2*m^2*Z^2 := by
    have hz' : 0 < Z := by omega
    have hm2 : m ≤ m^2 := Nat.le_self_pow (by decide) _
    have hZ2 : Z ≤ Z^2 := Nat.le_self_pow (by decide) _
    unfold ψ
    split_ifs <;> simp only [Int.natAbs_natCast,Int.natAbs_zero]
    · rw [mul_right_comm 2]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (he.2.le.trans hm2)) (htZ.le.trans hZ2)
    · exact (Nat.mul_le_mul_right _ he.2.le).trans (by
        rw [← pow_two]
        exact (Nat.le_mul_of_pos_left _ (by decide : 0<2)).trans
          (Nat.le_mul_of_pos_right _ (by positivity)))
    · rw [mul_assoc, pow_two Z]
      exact Nat.mul_le_mul (hm2.trans (Nat.le_mul_of_pos_left _ (by decide)))
        (Nat.mul_le_mul htZ.le (hqle.trans htZ.le))
    · exact Nat.zero_le _
  apply (Nat.mul_le_mul_right _ hsmall).trans
  rw [mul_assoc _ (Z^2),← pow_succ]
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide)) hz

/-- Two active primes suffice to find a cheap correction site. -/
theorem saving_of_den (hm : 0 < m) (hs : 1+b = 2^m) (hz : Z^3 ≤ b)
    (hc : 1 < (active 1 b).card) (hd : Z^2 ≤ den 1 b) : HasSaving b m Z := by
  obtain ⟨a,ha,d,hd',hne⟩ := one_lt_card.mp hc
  have ha' := (mem_filter.mp ha).1
  have hd'' := (mem_filter.mp hd').1
  by_cases hall : ∀ q ∈ b.primeFactors, q*Z ≤ b
  · have had : a*d ≤ den 1 b := by
      have hcpr := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha')
        (Nat.prime_of_mem_primeFactors hd'')).mpr hne
      have hb : 0 < b := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp ha').2.2
      exact Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (den_dvd _ _) hb)
        (hcpr.mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem (fun i => i) ha)
          (dvd_prod_of_mem (fun i => i) hd'))
    by_cases h : Z ≤ d
    · exact lift_at hm hs ha' ((Nat.mul_le_mul_left _ h).trans had) hall
    · rw [pow_two] at hd
      exact lift_at hm hs hd'' ((Nat.mul_le_mul_right Z (lt_of_not_ge h).le).trans hd) hall
  · push Not at hall
    obtain ⟨p,hp,hbig⟩ := hall
    by_cases h : p = a
    · exact large_prime_lift hm hs hz hp hbig hd'' (by rwa [h])
    · exact large_prime_lift hm hs hz hp hbig ha' h

/-- An inactive prime is smaller than m, so it can also absorb the carry. -/
theorem saving_two_factors (hm : 0 < m) (hs : 1+b = 2^m) (hz : Z^3 ≤ b)
    (hc : 1 < b.primeFactors.card) (hd : Z^2 ≤ den 1 b) (hmz : m ≤ Z) :
    HasSaving b m Z := by
  by_cases hall : ∀ q ∈ b.primeFactors, q*Z ≤ b
  · by_cases h : ∀ p ∈ b.primeFactors, p ∈ active 1 b
    · exact saving_of_den hm hs hz (hc.trans_le (card_le_card (fun p hp => h p hp))) hd
    push Not at h
    obtain ⟨p,hp,hnot⟩ := h
    have hdv : (p:ℤ) ∣ coeff 1 b p := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨hp,hne⟩)
    simp only [coeff,Pi.one_apply,mul_one,Int.natCast_dvd_natCast] at hdv
    obtain ⟨hpos,hlt⟩ := small_exponent hs hp
    have hpz := (Nat.le_of_dvd hpos hdv).trans (hlt.le.trans hmz)
    rw [pow_two] at hd
    exact lift_at hm hs hp ((Nat.mul_le_mul_right Z hpz).trans hd) hall
  · push Not at hall
    obtain ⟨p,hp,hbig⟩ := hall
    obtain ⟨a,ha,d,hd',hne⟩ := one_lt_card.mp hc
    by_cases h : p = a
    · exact large_prime_lift hm hs hz hp hbig hd' (by rwa [h])
    · exact large_prime_lift hm hs hz hp hbig ha h

/-- A composite Mersenne number always has at least two distinct prime factors.
For odd p, p² is one modulo 2(p+1). -/
theorem mersenne_composite {m b : ℕ} (hm : 2 ≤ m) (hs : 1+b = 2^m)
    (hc : ¬ b.Prime) : 1 < b.primeFactors.card := by
  have h4 : 4 ∣ 2^m := pow_dvd_pow 2 hm
  have hbig : 1 < b := by have := Nat.le_of_dvd (by positivity) h4; omega
  by_contra! h
  have hpos := card_pos.mpr (Nat.nonempty_primeFactors.mpr hbig)
  obtain ⟨p,hp⟩ := card_eq_one.mp (show b.primeFactors.card = 1 by omega)
  have hmem : p ∈ b.primeFactors := by rw [hp]; simp
  have hpr := Nat.prime_of_mem_primeFactors hmem
  have hp2 : p ≠ 2 := by
    have := Nat.dvd_of_mem_primeFactors hmem
    rintro rfl
    omega
  have hm1 := Nat.prod_primeFactors_pow_factorization (by omega : b ≠ 0)
  rw [hp,prod_singleton] at hm1
  have hpb := lt_of_le_of_ne (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hmem))
    (show p ≠ b by rintro rfl; contradiction)
  obtain ⟨j,hj⟩ := hpr.odd_of_ne_two hp2
  have hsquare : 2*(p+1) ∣ p^2-1 := by
    refine ⟨j,?_⟩
    rw [hj]
    have : (2*j+1)^2 = 2*(2*j+1+1)*j+1 := by ring
    omega
  have hmod (k : ℕ) : 2*(p+1) ∣ p^(2*k)-1 := by
    have hh := Nat.sub_dvd_pow_sub_pow (p^2) 1 k
    rw [one_pow,← pow_mul] at hh
    exact hsquare.trans hh
  generalize b.factorization p = e at hm1
  rcases Nat.even_or_odd e with ⟨k,hk⟩|⟨k,hk⟩
  · rw [hk,← two_mul] at hm1
    have hdiv : 4 ∣ 2*(p+1) := ⟨j+1,by omega⟩
    have := hdiv.trans (hmod k)
    omega
  · rw [hk,pow_succ] at hm1
    have hdiv : 2*(p+1) ∣ b-p := by
      have hh := dvd_mul_of_dvd_left (hmod k) p
      rwa [Nat.sub_mul,one_mul,← hm1] at hh
    have hpow : p+1 ∣ 2^m := by
      rw [← hs,show 1+b = (b-p)+(p+1) by omega]
      exact dvd_add ((dvd_mul_left _ _).trans hdiv) (dvd_refl _)
    obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hpow
    have him : i < m := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
    have htwice : 2*(p+1) ∣ 2^m := by
      rw [hi,mul_comm,← pow_succ]
      exact pow_dvd_pow _ him
    have hx : 2*(p+1) ∣ p+1 := by
      simpa only [show 2^m-(b-p) = p+1 by omega] using Nat.dvd_sub htwice hdiv
    have := Nat.le_of_dvd (by omega) hx
    omega

/-- Every coordinate denominator divides the one obtained from constant weight one. -/
theorem den_max (ψ : ℕ → ℤ) (b : ℕ) : den ψ b ∣ den 1 b := by
  apply prod_dvd_prod_of_subset
  intro p hp
  obtain ⟨hp,hnd⟩ := mem_filter.mp hp
  refine mem_filter.mpr ⟨hp,fun h => hnd ?_⟩
  simp only [coeff,Pi.one_apply,mul_one] at h
  exact dvd_mul_of_dvd_left h _

theorem den_of_saving (hm : 0 < m) (hs : 1+b = 2^m) (h : HasSaving b m Z) :
    Z ≤ 3*m^3*den 1 b := by
  obtain ⟨ψ,ha,hw,hu⟩ := h
  have hb : 0 < b := by
    have : 1 < 2^m := one_lt_pow₀ (by decide) hm.ne'
    omega
  have hl := (coordinate_lower Nat.prime_two hm hb hs ha hw).2
  have hd := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos (den_dvd 1 b) hb) (den_max ψ b)
  apply Nat.le_of_mul_le_mul_left _ hb
  calc
    b*Z ≤ den 1 b * (m*(ψ 2).natAbs) * Z := Nat.mul_le_mul_right _ (hl.trans (Nat.mul_le_mul_right _ hd))
    _ = den 1 b * m * ((ψ 2).natAbs * Z) := by ring
    _ ≤ den 1 b * m * (3*m^2*b) := Nat.mul_le_mul_left _ (hu 2)
    _ = b*(3*m^3*den 1 b) := by ring

/-- On odd prime exponents every prime of b is available in the lift. -/
theorem full_radical (hm : m.Prime) (hm2 : 2 < m) (hs : 1+b = 2^m) :
    active 1 b = b.primeFactors ∧ den 1 b = rad b := by
  have he : active 1 b = b.primeFactors := by
    apply filter_true_of_mem
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hstep := (mersenne_stride hm hm2 (k:=1) (by simpa using hs) hp).1
    have hl := Nat.le_of_dvd (by have := hpr.one_lt; omega : 0 < p-1) hstep
    obtain ⟨hu,hv⟩ := small_exponent hs hp
    simp only [coeff,Pi.one_apply,mul_one,Int.natCast_dvd_natCast]
    exact Nat.not_dvd_of_pos_of_lt hu (by omega)
  exact ⟨he,by rw [den,he,rad]⟩

/-- A two-sided finite transfer between a radical threshold and
a small derivative on the same triple, with no support bound. -/
theorem radical_transfer (hm : m.Prime) (hm2 : 2 < m) (hs : 1+b = 2^m)
    (hc : 1 < b.primeFactors.card) (hz : Z^3 ≤ b) :
    (Z^2 ≤ rad b → HasSaving b m Z) ∧ (HasSaving b m Z → Z ≤ 3*m^3*rad b) := by
  obtain ⟨ha,hd⟩ := full_radical hm hm2 hs
  rw [← hd]
  exact ⟨saving_of_den hm.pos hs hz (by rwa [ha]),den_of_saving hm.pos hs⟩

#print axioms large_prime_lift
#print axioms saving_of_den
#print axioms saving_two_factors
#print axioms mersenne_composite
#print axioms den_max
#print axioms den_of_saving
#print axioms full_radical
#print axioms radical_transfer
end Tier0.Pasten
