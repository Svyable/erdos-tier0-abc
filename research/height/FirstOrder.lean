import PadeGap
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

namespace Tier0.FermatRows.Height.Pade

/-- At an actual index the first Padé relation is even. A zero relation
    would force the second coefficient to be at least half the denominator. -/
theorem first_integral {p : ℕ} {b u v : ℤ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hb : 2*(p:ℤ) ≤ b) (hd : (p:ℤ) ∣ b*(b+1))
    (hn : u ≠ 0 ∨ v ≠ 0) (hv : 3*|v| ≤ b) :
    2 ≤ |q b p 1*u+r b p 1*v| := by
  have hq : q b p 1 = 2*b+1-p := by simp [q,poly]
  have hr : r b p 1 = 2*b+1+p := by simp [r,poly]
  have hodd := hp.eq_two_or_odd.resolve_left (by omega)
  let k := p/2
  have hk' : (p:ℤ) = 2*k+1 := by omega
  have he : q b p 1*u+r b p 1*v = 2*((b-k)*u+(b+k+1)*v) := by
    rw [hq,hr,hk']; ring
  have hz : q b p 1*u+r b p 1*v ≠ 0 := by
    intro h
    have h₁ : (p:ℤ) ∣ u+v := by
      obtain ⟨z,hz⟩ := hd
      refine ⟨(2*b+1)*(u-v)-4*z*(u+v),?_⟩
      rw [hq,hr] at h
      linear_combination (2*b+1)*h - 4*(u+v)*hz
    obtain ⟨l,hl⟩ := h₁
    have h₂ : q b p 1*l = -2*v := by
      apply mul_left_cancel₀ (show (p:ℤ) ≠ 0 by omega)
      rw [hq,hr] at h
      rw [hq]
      linear_combination h - (2*b+1-p)*hl
    have hl0 : l = 0 := by
      by_contra hne
      have ha := congrArg (fun z : ℤ => |z|) h₂
      have ht : 0 < q b p 1 := by omega
      have hl1 : 1 ≤ |l| := by have := abs_pos.mpr hne; omega
      simp only [abs_mul,abs_of_pos ht,abs_neg,abs_of_pos (by decide : (0:ℤ)<2)] at ha
      have := mul_le_mul_of_nonneg_left hl1 ht.le
      omega
    rw [hl0,mul_zero] at h₂ hl
    omega
  rw [he] at hz ⊢
  have ht := abs_pos.mpr (right_ne_zero_of_mul hz)
  rw [abs_mul,abs_of_pos (by decide : (0:ℤ) < 2)]
  omega

/-- Cubic smoothness is enough for the degree-one error. -/
theorem first_error {p : ℕ} {b v : ℤ} (hp : 7 ≤ p)
    (hb : 2*(p:ℤ) ≤ b) (hbig : (8*(p:ℤ))^3 < b) (hv : |v| ≤ b) :
    25*|v| * |err b p 1| ≤ b^p := by
  have hb1 : 1 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have he : |err b p 1| * (b+1)^2 ≤ ((p:ℤ)+2)^3*(b+1)^p := by
    have he := error_bound hb1 p 1
    norm_num [add_assoc] at he
    exact he
  have ht : ((p:ℤ)+2)^3 ≤ (2*(p:ℤ))^3 :=
    pow_le_pow_left₀ (by positivity) (by omega) _
  have hm : 50*((p:ℤ)+2)^3 ≤ b := by
    linarith only [ht,hbig,show 0 ≤ (p:ℤ)^3 by positivity]
  have h₁ := mul_le_mul_of_nonneg_left (power_control hb1 hb)
    (show 0 ≤ ((p:ℤ)+2)^3 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hm (show 0 ≤ b^p by positivity)
  have h₃ := mul_le_mul_of_nonneg_left (show b^2 ≤ (b+1)^2 by nlinarith)
    (abs_nonneg (err b p 1))
  have h₄ := mul_le_mul_of_nonneg_right hv (abs_nonneg (err b p 1))
  apply le_of_mul_le_mul_left _ hb0
  linarith only [h₃,he,h₁,h₂,mul_le_mul_of_nonneg_left h₄ hb0.le]

/-- A first-order integer obstruction, with no gap hypothesis. -/
theorem first_large {p : ℕ} {b u v : ℤ} (hp : p.Prime) (hp7 : 7 ≤ p)
    (hb : 2*(p:ℤ) ≤ b) (hbig : (8*(p:ℤ))^3 < b)
    (hd : (p:ℤ) ∣ b*(b+1)) (hn : u ≠ 0 ∨ v ≠ 0) (hv : 3*|v| ≤ b) :
    24*b^(p-1) < 25*|-(p:ℤ)*pair b p u v+b*u+(b+1)*v| := by
  have h (z : ℤ) : (p:ℤ)*wr p 1 z = z-z^p := by
    have hh := clear_F hp z
    unfold F at hh
    linarith only [hh]
  have he : -(p:ℤ)*pair b p u v+b*u+(b+1)*v = b^p*u+(b+1)^p*v := by
    simp only [pair,row,if_neg (show p ≠ 2 by omega)]
    linear_combination -u*h b - v*h (b+1)
  rw [he]
  have hb0 : 0 < b := by omega
  have hq : |q b p 1| ≤ 2*b := by simp only [q,poly,one_mul,abs_le]; omega
  have hs := first_integral hp hp7 hb hd hn hv
  have hr := first_error hp7 hb hbig (show |v| ≤ b by omega)
  have hj := abs_add_le (q b p 1*(b^p*u+(b+1)^p*v)) (v*err b p 1)
  have hid : q b p 1*(b^p*u+(b+1)^p*v) + v*err b p 1 =
      b^p*(q b p 1*u+r b p 1*v) := by unfold err; ring
  rw [hid,abs_mul (b^p),abs_of_pos (by positivity : 0 < b^p),
      abs_mul (q b p 1),abs_mul v] at hj
  have h₁ := mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ b^p)
  have h₂ := mul_le_mul_of_nonneg_right hq (abs_nonneg (b^p*u+(b+1)^p*v))
  have h₃ : b*b^(p-1) = b^p := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  apply lt_of_mul_lt_mul_left _ hb0.le
  linarith only [hj,hr,h₁,h₂,h₃,show 0 < b^p by positivity]

#print axioms first_integral
#print axioms first_error
#print axioms first_large
end Tier0.FermatRows.Height.Pade
