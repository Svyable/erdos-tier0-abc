import SharpSupport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Pade
open Finset

/-- Any allowable coefficient height, all primes of T, and either sign. -/
theorem exact_hit {c : ℕ} (hc : 1 < c) (h15 : 15 ∣ c-1) (hs : Smooth c) (H : ℤ) :
    Hit c H ↔ 29*(↑((c-1)/15):ℤ)+2 ≤ 7*H := by
  obtain ⟨t,ht⟩ := h15
  have hb : (↑((c-1):ℕ):ℤ) = 15*(t:ℤ) := by exact_mod_cast ht
  have ht1 : 1 ≤ (t:ℤ) := by omega
  rw [show (c-1)/15 = t by omega]
  constructor
  · rintro ⟨hH,s,u,v,ha,hd,hn,hw⟩
    by_contra! hbad
    have hh : 3*H ≤ (↑((c-1):ℕ):ℤ) := by omega
    have hw0 := abs_nonneg (total (↑((c-1):ℕ):ℤ) s u v)
    obtain ⟨j,k,x,y,a,d,box,he⟩ := box_of_rep hc hs (by omega) hh (by omega)
      (show Rep c H (total (↑((c-1):ℕ):ℤ) s u v) from ⟨s,u,v,ha,hd,rfl⟩)
    rw [← he,hb] at hw hn
    exact (not_le.mpr hbad) (Three.lower ht1 box hn hw)
  · intro hh
    obtain ⟨j,k,x,y,a,d,h,hn,hw⟩ := (Three.threshold ht1).mpr hh
    have hr := rep_of_box (c:=c) ⟨t,ht⟩ h
    rw [hb] at hr
    obtain ⟨s,u,v,ha,hd,he⟩ := hr
    refine ⟨by omega,s,u,v,ha,hd,?_⟩
    dsimp only
    rw [he,hb]
    exact ⟨hn,hw⟩

theorem rep_neg {c : ℕ} {H w : ℤ} (hr : Rep c H w) : Rep c H (-w) := by
  obtain ⟨s,u,v,ha,hd,rfl⟩ := hr
  refine ⟨s,fun i => -u i,fun i => -v i,?_,hd,?_⟩
  · intro i hi
    simpa only [neg_ne_zero,abs_neg] using ha i hi
  · unfold total
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    unfold pair
    ring

/-- Full signed spectrum in the open interval excluding zero. -/
def Spectrum (c : ℕ) : Prop :=
  let t := (↑((c-1)/15):ℤ)
  let T := (↑((c-1)*c):ℤ)
  ∀ H w : ℤ, 0 ≤ H → H ≤ 5*t → w ≠ 0 → 6*|w| < T →
    (Rep c H w ↔
      (15*|w| = 2*T ∧ 29*t+2 ≤ 7*H) ∨ (30*|w| = T ∧ Three.UnitBudget t H))

theorem spectrum {c : ℕ} (hc : 1 < c) (h15 : 15 ∣ c-1) (hs : Smooth c) :
    Spectrum c := by
  obtain ⟨t,ht⟩ := h15
  have hb : (↑((c-1):ℕ):ℤ) = 15*(t:ℤ) := by exact_mod_cast ht
  have hc' : (c:ℤ) = 15*(t:ℤ)+1 := by omega
  have ht1 : 1 ≤ (t:ℤ) := by omega
  have hp : 0 < (15*(t:ℤ))*(15*(t:ℤ)+1) := by
    have : 0 < (t:ℤ) := by omega
    positivity
  unfold Spectrum
  dsimp only
  rw [show (c-1)/15=t by omega, Nat.cast_mul,hb,hc']
  intro H w hH hh hn hw
  constructor
  · intro hr
    obtain ⟨j,k,x,y,a,d,box,he⟩ := box_of_rep hc hs hH (by omega)
      (by rw [hb]; omega) hr
    rw [hb] at he
    have eq := Three.decode (15*t) j k x y a d
    rw [he] at eq
    have hq : Three.code (15*t) j k x y a d ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at eq
      omega
    have heq := congrArg (fun z : ℤ => |z|) eq
    rw [abs_mul,abs_neg,abs_of_pos (show (0:ℤ)<30 by decide),
        abs_mul (15*(t:ℤ)*(15*t+1)),abs_of_pos hp] at heq
    have hm : |Three.code (15*t) j k x y a d| ≤ 4 := by
      by_contra! hbad
      have := mul_le_mul_of_nonneg_left
        (show 5 ≤ |Three.code (15*t) j k x y a d| by omega) hp.le
      linarith only [this,hw,heq]
    rcases Three.short_codes ht1 box hh hm hq with h4|⟨h1,hu⟩
    · rw [h4] at heq
      left
      exact ⟨by omega,Three.lower ht1 box (by rw [he]; exact hn) (by rw [he]; exact hw)⟩
    · rw [h1] at heq
      exact Or.inr ⟨by omega,hu⟩
  · intro h
    have hr : Rep c H |w| := by
      rcases h with ⟨he,h4⟩|⟨he,h1⟩
      · obtain ⟨j,k,x,y,a,d,box,eq⟩ := Three.upper ht1 h4
        have h' := rep_of_box (c:=c) ⟨t,ht⟩ box
        rw [hb] at h'
        rwa [show |w| = Three.value (15*t) j k x y a d by omega]
      · obtain ⟨j,k,x,y,a,d,box,eq⟩ := Three.unit_upper ht1 hh h1
        have h' := rep_of_box (c:=c) ⟨t,ht⟩ box
        rw [hb] at h'
        rwa [show |w| = Three.value (15*t) j k x y a d by omega]
    rcases le_total 0 w with hpos|hneg
    · rwa [abs_of_nonneg hpos] at hr
    · rw [abs_of_nonpos hneg] at hr
      simpa only [neg_neg] using rep_neg hr

#print axioms exact_hit
#print axioms rep_neg
#print axioms spectrum
end Tier0.FermatRows.Height.Pade
