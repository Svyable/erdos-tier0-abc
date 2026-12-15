import Range
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Three

/-- Four small-index rows and the two rows at 5. Zero coefficients are allowed. -/
def value (b j k x y u v : ℤ) : ℤ :=
  pair b 2 j k + pair b 3 x y + pair b 5 u v

def Box (H j k x y u v : ℤ) : Prop :=
  |j| ≤ H ∧ |k| ≤ H ∧ |x| ≤ H ∧ |y| ≤ H ∧ |u| ≤ H ∧ |v| ≤ H

def carry (b u v : ℤ) := (u+v)*(b-2)+5*v

def code (b j k x y u v : ℤ) :=
  6*(carry b u v*(b^2+b+1)+(u+v)*(2*b+1)) +
  10*(x*(b-1)+y*(b+2)) + 15*(j*(b-1)+k*b)

theorem decode (b j k x y u v : ℤ) :
    -30 * value b j k x y u v = b*(b+1)*code b j k x y u v := by
  have h (p : ℕ) (hp : p.Prime) (z : ℤ) : (p:ℤ)*wr p 1 z = z-z^p := by
    have hh := clear_F hp z
    unfold F at hh
    linarith
  have ha := h 2 Nat.prime_two b
  have hb := h 2 Nat.prime_two (b+1)
  have hc := h 3 Nat.prime_three b
  have hd := h 3 Nat.prime_three (b+1)
  have he := h 5 (by decide) b
  have hf := h 5 (by decide) (b+1)
  norm_num only [Nat.cast_ofNat] at ha hb hc hd he hf
  norm_num [value, pair, row, code, carry]
  linear_combination -15*j*(b+1)*ha - 15*k*b*hb - 10*x*hc - 10*y*hd - 6*u*he - 6*v*hf

theorem envelope {b H j k x y u v M : ℤ} (hb : 15 ≤ b)
    (h : Box H j k x y u v) (hs : |u+v| ≤ M)
    (hn : |code b j k x y u v| ≤ 4) :
    6*|carry b u v| *(b^2+b+1) ≤ 4+6*M*(2*b+1)+H*(50*b-5) := by
  obtain ⟨hj,hk,hx,hy,_,_⟩ := h
  simp only [abs_le] at hj hk hx hy hs hn
  have aux {a z w : ℤ} (hz : -w ≤ z ∧ z ≤ w) (ha : 0 ≤ a) :
      -w*a ≤ z*a ∧ z*a ≤ w*a :=
    ⟨mul_le_mul_of_nonneg_right hz.1 ha, mul_le_mul_of_nonneg_right hz.2 ha⟩
  have h₁ := aux hj (show 0 ≤ b-1 by omega)
  have h₂ := aux hk (show 0 ≤ b by omega)
  have h₃ := aux hx (show 0 ≤ b-1 by omega)
  have h₄ := aux hy (show 0 ≤ b+2 by omega)
  have h₅ := aux hs (show 0 ≤ 2*b+1 by omega)
  unfold code at hn
  rcases le_total 0 (carry b u v) with he|he
  · rw [abs_of_nonneg he]
    linarith only [h₁.1,h₂.1,h₃.1,h₄.1,h₅.1,hn.2]
  · rw [abs_of_nonpos he]
    linarith only [h₁.2,h₂.2,h₃.2,h₄.2,h₅.2,hn.1]

theorem force_five_linear {t H j k x y u v : ℤ} (ht : 1 ≤ t)
    (h : Box H j k x y u v) (hh : H ≤ 5*t)
    (hn : |code (15*t) j k x y u v| ≤ 4)
    (hne : code (15*t) j k x y u v ≠ 0) :
    (u+v = -1 ∧ v = 3*t) ∨ (u+v = 1 ∧ v = -3*t) := by
  have hb : 15 ≤ 15*t := by omega
  have hu := abs_le.mp h.2.2.2.2.1
  have hv := abs_le.mp h.2.2.2.2.2
  have ht2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ t by omega)
  have htH := mul_le_mul_of_nonneg_right hh (show 0 ≤ t by omega)
  have step (m : ℤ) (hm : m ≤ |carry (15*t) u v|) :=
    mul_le_mul_of_nonneg_right hm (show 0 ≤ (15*t)^2+15*t+1 by nlinarith)
  have hd : |carry (15*t) u v| ≤ 4 := by
    by_contra! hbad
    have h1 := envelope hb h (show |u+v| ≤ 2*H by rw [abs_le]; omega) hn
    have h2 := step 5 (by omega)
    linarith only [h1,h2,htH,ht2,ht,hh]
  have hs : |u+v| ≤ 1 := by
    unfold carry at hd
    rw [abs_le] at hd
    by_contra! hbad
    rcases (show 2 ≤ u+v ∨ u+v ≤ -2 by by_contra! he; have hf : |u+v| ≤ 1 := abs_le.mpr (by omega); omega) with he|he
    · have he' := mul_le_mul_of_nonneg_right (show 2 ≤ u+v by omega)
        (show 0 ≤ 15*t-2 by omega)
      omega
    · have he' := mul_le_mul_of_nonneg_right (show u+v ≤ -2 by omega)
        (show 0 ≤ 15*t-2 by omega)
      omega
  have hd' : |carry (15*t) u v| ≤ 2 := by
    by_contra! hbad
    have h1 := envelope hb h hs hn
    have h2 := step 3 (by omega)
    linarith only [h1,h2,htH,ht2,ht,hu]
  unfold carry at hd'
  rw [abs_le] at hd' hs hn
  rcases (show u+v = -1 ∨ u+v = 0 ∨ u+v = 1 by omega) with ha|ha|ha
  · rw [ha, neg_one_mul] at hd'
    omega
  · unfold code carry at hn hne
    rw [ha,zero_mul,zero_mul,zero_add,add_zero,mul_assoc] at hn hne
    omega
  · rw [ha,one_mul] at hd'
    omega


theorem force_five {t H j k x y u v : ℤ} (ht : 1 ≤ t)
    (h : Box H j k x y u v) (hh : 7*H ≤ 29*t+1)
    (hn : |code (15*t) j k x y u v| ≤ 4)
    (hne : code (15*t) j k x y u v ≠ 0) :
    (u+v = -1 ∧ v = 3*t) ∨ (u+v = 1 ∧ v = -3*t) := by
  exact force_five_linear ht h (by omega) hn hne

theorem impossible {t H j k x y u v : ℤ} (ht : 1 ≤ t)
    (h : Box H j k x y u v) (hh : 7*H ≤ 29*t+1)
    (hn : |code (15*t) j k x y u v| ≤ 4)
    (hs : u+v = -1) (hv : v = 3*t) : False := by
  obtain ⟨hj,hk,hx,hy,_,_⟩ := h
  simp only [abs_le] at hj hk hx hy
  let L := 36*t + 2*(x+y) + 3*(j+k)
  let r := L*(15*t)-2*x+4*y-3*j
  have eq : code (15*t) j k x y u v = 6 + 5*r := by
    unfold code carry
    rw [hs,hv]
    unfold r L
    ring
  rw [eq, abs_le] at hn
  have hr : -2 ≤ r ∧ r ≤ -1 := by omega
  have el : L = 36*t + 2*(x+y) + 3*(j+k) := rfl
  have er : r = L*(15*t)-2*x+4*y-3*j := rfl
  have hL : L = -1 := by
    rcases (show L ≤ -2 ∨ L = -1 ∨ L = 0 ∨ 1 ≤ L by omega) with he|he|he|he
    · have := mul_le_mul_of_nonneg_right he (show 0 ≤ 15*t by omega)
      omega
    · exact he
    · rw [he,zero_mul] at er
      omega
    · have he2 : 15*t-1 ≤ L*(15*t)-L := by
        have := mul_le_mul_of_nonneg_right he (show 0 ≤ 15*t-1 by omega)
        linarith only [this]
      omega
  rw [hL,neg_one_mul] at er
  have e1 : 2*y+k = -7*t-1 := by omega
  have e2 : 2*x+3*j+2*k = -29*t := by omega
  have e3 : x = -H ∧ k = -H ∧ j = -H := by omega
  omega

theorem lower {t H j k x y u v : ℤ} (ht : 1 ≤ t)
    (h : Box H j k x y u v)
    (hne : value (15*t) j k x y u v ≠ 0)
    (hw : 6*|value (15*t) j k x y u v| < (15*t)*(15*t+1)) :
    29*t+2 ≤ 7*H := by
  have hd := decode (15*t) j k x y u v
  have hn : code (15*t) j k x y u v ≠ 0 := by
    intro he
    rw [he,mul_zero] at hd
    omega
  have hc : |code (15*t) j k x y u v| ≤ 4 := by
    by_contra! hbad
    have ht' : 0 < t := by omega
    have hp : 0 < (15*t)*(15*t+1) := by positivity
    have h5 := mul_le_mul_of_nonneg_left
      (show 5 ≤ |code (15*t) j k x y u v| by omega) hp.le
    have he := congrArg (fun z : ℤ => |z|) hd
    simp only [abs_mul, abs_neg, abs_of_pos ht', abs_of_pos (show 0 < 15*t+1 by omega),
      abs_of_pos (show (0:ℤ) < 30 by decide),abs_of_pos (show (0:ℤ) < 15 by decide)] at he
    linarith only [he,h5,hw]
  by_contra! hbad
  have hh : 7*H ≤ 29*t+1 := by omega
  rcases force_five ht h hh hc hn with h1|h1
  · exact impossible ht h hh hc h1.1 h1.2
  · have he : code (15*t) (-j) (-k) (-x) (-y) (-u) (-v) = -code (15*t) j k x y u v := by
      unfold code carry
      ring
    have h' : Box H (-j) (-k) (-x) (-y) (-u) (-v) := by simpa only [Box,abs_neg] using h
    exact impossible ht h' hh (by rw [he,abs_neg]; exact hc) (by omega) (by omega)

theorem upper {t H : ℤ} (ht : 1 ≤ t) (hh : 29*t+2 ≤ 7*H) :
    ∃ j k x y u v : ℤ, Box H j k x y u v ∧
      15 * value (15*t) j k x y u v = 2 * ((15*t)*(15*t+1)) := by
  let m := (29*t+8)/7
  let d := 7*m - 29*t
  let J := d%2
  let K := 1-J
  let X := (d-3*J-2*K)/2
  let k := K-m
  let j := J-m
  let x := X-m
  let y := (-7*t-1-k)/2
  have e1 : 2*y+k = -7*t-1 := by omega
  have e2 : 2*x+3*j+2*k = -29*t := by omega
  refine ⟨j,k,x,y,-1-3*t,3*t,?_,?_⟩
  · simp only [Box,abs_le]
    omega
  · have he : code (15*t) j k x y (-1-3*t) (3*t) = -4 := by
      unfold code carry
      linear_combination (5*(15*t)+10)*e1 + (5*(15*t)-5)*e2
    have hd := decode (15*t) j k x y (-1-3*t) (3*t)
    rw [he] at hd
    linarith only [hd]

/-- Exact threshold for a nonzero value strictly below one sixth of the product. -/
theorem threshold {t H : ℤ} (ht : 1 ≤ t) :
    (∃ j k x y u v : ℤ, Box H j k x y u v ∧ value (15*t) j k x y u v ≠ 0 ∧
        6*|value (15*t) j k x y u v| < (15*t)*(15*t+1)) ↔ 29*t+2 ≤ 7*H := by
  constructor
  · rintro ⟨j,k,x,y,u,v,h,hn,hw⟩
    exact lower ht h hn hw
  · intro hh
    obtain ⟨j,k,x,y,u,v,h,he⟩ := upper ht hh
    have ht' : 0 < t := by omega
    have hp : 0 < (15*t)*(15*t+1) := by positivity
    have hw : 0 < value (15*t) j k x y u v := by linarith
    refine ⟨j,k,x,y,u,v,h,hw.ne',?_⟩
    rw [abs_of_pos hw]
    linarith

#print axioms decode
#print axioms envelope
#print axioms force_five_linear
#print axioms force_five
#print axioms impossible
#print axioms lower
#print axioms upper
#print axioms threshold
end Tier0.FermatRows.Height.Three
