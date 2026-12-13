import Denominator

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.Pasten

variable {a b c : ℕ} {ψ : ℕ → ℤ} {t : ℤ}

theorem right_factor (hab : a.Coprime b) :
    (b:ℤ) ∣ t * wr ψ a b ↔ (den ψ b:ℤ) ∣ t := by
  rw [← den_iff, wr, mul_sub, mul_left_comm t (a:ℤ), mul_left_comm t (b:ℤ),
    dvd_sub_left (dvd_mul_right (b:ℤ) _)]
  exact ⟨fun h => hab.symm.isCoprime.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h _⟩

theorem left_factor (hab : a.Coprime b) :
    (a:ℤ) ∣ t * wr ψ a b ↔ (den ψ a:ℤ) ∣ t := by
  rw [show wr ψ a b = -wr ψ b a by unfold wr; ring, mul_neg, dvd_neg]
  exact right_factor hab.symm

theorem mul_factor (hab : a.Coprime b) :
    ((a*b:ℕ):ℤ) ∣ t ↔ (a:ℤ) ∣ t ∧ (b:ℤ) ∣ t := by
  simp only [Int.natCast_dvd]
  exact ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
    fun h => hab.mul_dvd_of_dvd_of_dvd h.1 h.2⟩

theorem coprime_den (hab : a.Coprime b) :
    (den ψ a).Coprime (den ψ b) :=
  (hab.coprime_dvd_left (den_dvd ψ a)).coprime_dvd_right (den_dvd ψ b)

theorem rotate (hc : a+b=c) (h : AdditiveAt ψ a b c) : wr ψ a b = wr ψ a c := by
  have he : (a:ℤ)+b=c := by exact_mod_cast hc
  unfold wr
  unfold AdditiveAt at h
  rw [← h, ← he]
  ring

/-- Exact denominator of the normalized Wronskian for a primitive additive triple. -/
theorem wr_den_iff (hab : a.Coprime b) (hc : a+b=c) (h : AdditiveAt ψ a b c) :
    ((a*b*c:ℕ):ℤ) ∣ t * wr ψ a b ↔ ((den ψ a * den ψ b * den ψ c:ℕ):ℤ) ∣ t := by
  have hac : a.Coprime c := hc ▸ Nat.coprime_self_add_right.mpr hab
  have hbc : b.Coprime c := by rw [← hc,add_comm]; exact Nat.coprime_self_add_right.mpr hab.symm
  have h₁ : (c:ℤ) ∣ t * wr ψ a b ↔ (den ψ c:ℤ) ∣ t := by
    rw [rotate hc h]; exact right_factor hac
  rw [mul_factor (hac.mul_left hbc),mul_factor hab,left_factor hab,right_factor hab,h₁,
    mul_factor ((coprime_den hac).mul_left (coprime_den hbc)),mul_factor (coprime_den hab)]

/-- For a reduced fraction the denominator is determined by its clearing multiples. -/
theorem gcd_from_clearing {n d w : ℕ} (hn : 0<n)
    (h : ∀ k : ℕ, n ∣ k*w ↔ d ∣ k) : d * n.gcd w = n := by
  let g := n.gcd w
  have hg : 0<g := Nat.gcd_pos_of_pos_left w hn
  have hgn : g ∣ n := Nat.gcd_dvd_left n w
  have hgw : g ∣ w := Nat.gcd_dvd_right n w
  have key (k : ℕ) : n ∣ k*w ↔ n/g ∣ k := by
    have eqn := Nat.mul_div_cancel' hgn
    have eqw := Nat.mul_div_cancel' hgw
    have cp : (n/g).Coprime (w/g) := Nat.coprime_div_gcd_div_gcd hg
    have he : n ∣ k*w ↔ g*(n/g) ∣ g*(k*(w/g)) := by
      rw [eqn, mul_left_comm g k, eqw]
    rw [he,Nat.mul_dvd_mul_iff_left hg]
    exact ⟨cp.dvd_of_dvd_mul_right,fun hd => dvd_mul_of_dvd_left hd _⟩
  have hd : d=n/g := Nat.dvd_antisymm ((h _).mp ((key _).mpr (dvd_refl _)))
    ((key _).mp ((h _).mpr (dvd_refl _)))
  rw [hd]
  exact Nat.div_mul_cancel hgn

theorem wr_gcd (ht : 0<a*b*c) (hab : a.Coprime b) (hc : a+b=c) (h : AdditiveAt ψ a b c) :
    den ψ a * den ψ b * den ψ c * (a*b*c).gcd (wr ψ a b).natAbs = a*b*c := by
  apply gcd_from_clearing ht
  intro k
  have he := wr_den_iff (t:=(k:ℤ)) hab hc h
  rwa [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_natCast,Int.natCast_dvd_natCast] at he

#print axioms right_factor
#print axioms left_factor
#print axioms mul_factor
#print axioms coprime_den
#print axioms rotate
#print axioms wr_den_iff
#print axioms gcd_from_clearing
#print axioms wr_gcd
end Tier0.Pasten
