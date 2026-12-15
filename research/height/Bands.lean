import Exact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Three

/-- The extra five units for even H come from two odd coefficients,
    of weights three and two. -/
def UnitBudget (t H : ℤ) : Prop := 34*t+1+5*((H+1)%2) ≤ 7*H

theorem normalized {t H j k x y u v : ℤ} (ht : 1 ≤ t)
    (h : Box H j k x y u v) (hh : H ≤ 5*t)
    (hn : |code (15*t) j k x y u v| ≤ 4)
    (hs : u+v = -1) (hv : v = 3*t) :
    |code (15*t) j k x y u v| = 4 ∨
      (|code (15*t) j k x y u v| = 1 ∧ UnitBudget t H) := by
  obtain ⟨hj,hk,hx,hy,_,_⟩ := h
  simp only [abs_le] at hj hk hx hy
  let L := 36*t + 2*(x+y) + 3*(j+k)
  let r := L*(15*t)-2*x+4*y-3*j
  have eq : code (15*t) j k x y u v = 6+5*r := by
    unfold code carry
    rw [hs,hv]
    unfold r L
    ring
  rw [eq,abs_le] at hn
  have hr : r = -2 ∨ r = -1 := by omega
  rw [eq]
  rcases hr with hr|hr
  · left; rw [hr]; decide
  right
  refine ⟨by rw [hr]; decide,?_⟩
  have el : L = 36*t + 2*(x+y) + 3*(j+k) := rfl
  have er : r = L*(15*t)-2*x+4*y-3*j := rfl
  have hL : -2 ≤ L ∧ L ≤ 0 := by
    constructor
    · by_contra! hbad
      have h₁ := mul_le_mul_of_nonneg_right (show L ≤ -3 by omega)
        (show 0 ≤ 15*t+2 by omega)
      linarith only [h₁,er,el,hr,ht,hx.1,hj.1,hk.1,hh]
    · by_contra! hbad
      have h₁ := mul_le_mul_of_nonneg_right (show 1 ≤ L by omega)
        (show 0 ≤ 15*t-1 by omega)
      linarith only [h₁,er,el,hr,ht,hy.1,hk.1,hh]
  have hL' : L = -2 := by
    rcases (show L = -2 ∨ L = -1 ∨ L = 0 by omega) with he|he|he
    · exact he
    · rw [he,neg_one_mul] at er; omega
    · rw [he,zero_mul] at er; omega
  rw [hL'] at er
  have e1 : 2*y+k = -2*t-1 := by omega
  have e2 : 2*x+3*j+2*k = -34*t-1 := by omega
  have hj' : -H+(H+1)%2 ≤ j := by omega
  have hk' : -H+(H+1)%2 ≤ k := by omega
  unfold UnitBudget
  omega

theorem short_codes {t H j k x y u v : ℤ} (ht : 1 ≤ t)
    (h : Box H j k x y u v) (hh : H ≤ 5*t)
    (hn : |code (15*t) j k x y u v| ≤ 4)
    (hne : code (15*t) j k x y u v ≠ 0) :
    |code (15*t) j k x y u v| = 4 ∨
      (|code (15*t) j k x y u v| = 1 ∧ UnitBudget t H) := by
  rcases force_five_linear ht h hh hn hne with h1|h1
  · exact normalized ht h hh hn h1.1 h1.2
  · have he : code (15*t) (-j) (-k) (-x) (-y) (-u) (-v) = -code (15*t) j k x y u v := by
      unfold code carry
      ring
    have h' : Box H (-j) (-k) (-x) (-y) (-u) (-v) := by simpa only [Box,abs_neg] using h
    rw [← abs_neg (code _ _ _ _ _ _ _),← he]
    exact normalized ht h' hh (by rw [he,abs_neg]; exact hn) (by omega) (by omega)

theorem unit_upper {t H : ℤ} (ht : 1 ≤ t) (hh : H ≤ 5*t) (h : UnitBudget t H) :
    ∃ j k x y u v : ℤ, Box H j k x y u v ∧
      30 * value (15*t) j k x y u v = (15*t)*(15*t+1) := by
  unfold UnitBudget at h
  let k := -H+(H+1)%2
  let x := (-34*t-1-5*k)/2
  let y := (-2*t-1-k)/2
  have e1 : 2*y+k = -2*t-1 := by omega
  have e2 : 2*x+5*k = -34*t-1 := by omega
  refine ⟨-k,-k,-x,-y,1+3*t,-3*t,?_,?_⟩
  · simp only [Box,abs_le]; omega
  · have he : code (15*t) (-k) (-k) (-x) (-y) (1+3*t) (-3*t) = -1 := by
      unfold code carry
      linear_combination -(75*t+10)*e1 - (75*t-5)*e2
    have hd := decode (15*t) (-k) (-k) (-x) (-y) (1+3*t) (-3*t)
    rw [he] at hd
    linarith only [hd]

#print axioms normalized
#print axioms short_codes
#print axioms unit_upper
end Tier0.FermatRows.Height.Three
