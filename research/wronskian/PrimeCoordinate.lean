import WronskianDen

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten

variable {q m b : ℕ} {ψ : ℕ → ℤ}

theorem deriv_one (ψ : ℕ → ℤ) : deriv ψ 1 = 0 := by simp [deriv]

theorem wr_one (ψ : ℕ → ℤ) (b : ℕ) : wr ψ 1 b = deriv ψ b := by
  simp [wr,deriv_one]

theorem power_eval (hq : q.Prime) (hm : 0<m) :
    deriv ψ (q^m) = ((q^m/q:ℕ):ℤ) * ((m:ℤ)*ψ q) := by
  simp [deriv, Nat.primeFactors_pow q hm.ne', hq.primeFactors, coeff,
    Nat.factorization_pow, Finsupp.smul_apply,hq.factorization_self]

theorem coordinate_eval (hq : q.Prime) (hm : 0<m) (h : AdditiveAt ψ 1 b (q^m)) :
    deriv ψ b = ((q^m/q:ℕ):ℤ) * ((m:ℤ)*ψ q) := by
  unfold AdditiveAt at h
  rwa [deriv_one,zero_add,power_eval hq hm] at h

/-- Every denominator on b is already determined by the single coordinate at q. -/
theorem coordinate_gcd (hq : q.Prime) (hm : 0<m) (hb : 0<b) (hs : 1+b=q^m)
    (h : AdditiveAt ψ 1 b (q^m)) :
    den ψ b * b.gcd (m*(ψ q).natAbs) = b := by
  have hd : q ∣ q^m := (dvd_refl q).pow hm.ne'
  have cp : b.Coprime (q^m/q) := by
    have hbc : b.Coprime (q^m) := by
      rw [← hs,add_comm]
      exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right b)
    exact hbc.coprime_dvd_right (Nat.div_dvd_of_dvd hd)
  apply gcd_from_clearing hb
  intro k
  have he := den_iff (ψ:=ψ) (n:=b) (t:=(k:ℤ))
  rw [coordinate_eval hq hm h,Int.natCast_dvd,Int.natCast_dvd_natCast,
    Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,
    Int.natAbs_natCast,mul_left_comm k] at he
  rw [← he]
  exact ⟨fun hx => dvd_mul_of_dvd_right hx _,cp.dvd_of_dvd_mul_left⟩

theorem coordinate_lower (hq : q.Prime) (hm : 0<m) (hb : 0<b) (hs : 1+b=q^m)
    (h : AdditiveAt ψ 1 b (q^m)) (hw : wr ψ 1 b ≠ 0) :
    ψ q ≠ 0 ∧ b ≤ den ψ b * (m*(ψ q).natAbs) := by
  have hq0 : ψ q ≠ 0 := by
    intro he
    rw [wr_one, coordinate_eval hq hm h, he,mul_zero,mul_zero] at hw
    exact hw rfl
  refine ⟨hq0,?_⟩
  have hh := Nat.le_of_dvd (Nat.mul_pos hm (Int.natAbs_pos.mpr hq0))
    (Nat.gcd_dvd_right b (m*(ψ q).natAbs))
  exact (coordinate_gcd hq hm hb hs h).symm.le.trans (Nat.mul_le_mul_left _ hh)

#print axioms deriv_one
#print axioms wr_one
#print axioms power_eval
#print axioms coordinate_eval
#print axioms coordinate_gcd
#print axioms coordinate_lower
end Tier0.Pasten
