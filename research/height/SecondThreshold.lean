import Spectrum
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Pade

/-- A nonzero value strictly smaller in magnitude than the first witness. -/
def DeepHit (c : ℕ) (H : ℤ) : Prop :=
  1 ≤ H ∧ ∃ w : ℤ, Rep c H w ∧ w ≠ 0 ∧ 15*|w| < 2*(↑((c-1)*c):ℤ)

theorem unit_available {c t : ℕ} (hc : 1 < c) (ht : c-1 = 15*t) (hs : Smooth c) :
    Three.UnitBudget (t:ℤ) (5*t) := by
  have ht2 : t ≠ 2 := by
    intro he
    have h : c = 31 := by omega
    subst c
    exact (by decide : ¬((8*(31:ℤ))^3 < (↑((31-1):ℕ):ℤ)))
      (hs 31 (by decide) (by decide) (by decide))
  have ht4 : t ≠ 4 := by
    intro he
    have h : c = 61 := by omega
    subst c
    exact (by decide : ¬((8*(61:ℤ))^3 < (↑((61-1):ℕ):ℤ)))
      (hs 61 (by decide) (by decide) (by decide))
  unfold Three.UnitBudget
  omega

theorem exact_deep {c : ℕ} (hc : 1 < c) (h15 : 15 ∣ c-1) (hs : Smooth c) (H : ℤ) :
    DeepHit c H ↔ Three.UnitBudget (↑((c-1)/15):ℤ) H := by
  have hsp := spectrum hc h15 hs
  obtain ⟨t,ht⟩ := h15
  have hb : (↑((c-1):ℕ):ℤ) = 15*(t:ℤ) := by exact_mod_cast ht
  have ht1 : 1 ≤ (t:ℤ) := by omega
  have hT : (↑((c-1)*c):ℤ) = (15*(t:ℤ))*(15*(t:ℤ)+1) := by
    rw [Nat.cast_mul,hb,show (c:ℤ)=15*(t:ℤ)+1 by omega]
  have hpos : (0:ℤ) < ↑((c-1)*c) := by
    exact_mod_cast Nat.mul_pos (show 0 < c-1 by omega) (show 0 < c by omega)
  have ht' : (c-1)/15 = t := by omega
  rw [ht']
  unfold Spectrum at hsp
  dsimp only at hsp
  rw [ht'] at hsp
  constructor
  · rintro ⟨hH,w,hr,hn,hw⟩
    by_cases hh : H ≤ 5*(t:ℤ)
    · rcases (hsp H w (by omega) hh hn (by omega)).mp hr with ⟨he,_⟩|⟨_,hu⟩
      · omega
      · exact hu
    · unfold Three.UnitBudget
      omega
  · intro h
    have hu : Three.UnitBudget (t:ℤ) (min H (5*t)) := by
      rcases le_total H (5*(t:ℤ)) with hl|hl
      · rwa [min_eq_left hl]
      · rw [min_eq_right hl]
        exact unit_available hc ht hs
    obtain ⟨j,k,x,y,a,d,box,eq⟩ := Three.unit_upper ht1 (min_le_right _ _) hu
    have he : 30*Three.value (↑((c-1):ℕ):ℤ) j k x y a d = ↑((c-1)*c) := by
      rw [hb,hT,eq]
    have hbox : Three.Box H j k x y a d := by
      unfold Three.Box at box ⊢
      omega
    have hp : 0 < Three.value (↑((c-1):ℕ):ℤ) j k x y a d := by omega
    refine ⟨?_,_,rep_of_box (c:=c) ⟨t,ht⟩ hbox,hp.ne',?_⟩
    · unfold Three.UnitBudget at h
      omega
    · rw [abs_of_pos hp]
      omega

#print axioms unit_available
#print axioms exact_deep
end Tier0.FermatRows.Height.Pade
