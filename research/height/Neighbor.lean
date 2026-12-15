import FirstOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Pade
open Finset

theorem near_power_bound {b : ℤ} {d : ℕ} (hb : 1 ≤ b) (hd : 200*(d:ℤ) ≤ b) :
    100*(b+1)^d ≤ 101*b^d := by
  cases d with
  | zero => norm_num
  | succ d =>
    have ha := (adjacent hb d).2
    push_cast at hd
    have hp := power_control hb (show 2*(d:ℤ) ≤ b by omega)
    have h₁ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (d:ℤ)+1)
    have h₂ := mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ b^d)
    rw [pow_succ b] at ha ⊢
    linarith only [ha,h₁,h₂]

theorem row_scaled {d : ℕ} (h : d.Prime) {x : ℤ} (hx : 1 ≤ x) :
    (d:ℤ)*|wr d 1 x| ≤ x^d := by
  have hf := clear_F h x
  have hu := le_self_pow₀ hx h.ne_zero
  have hd : 0 < (d:ℤ) := by exact_mod_cast h.pos
  have hg : 0 ≤ F d x := nonneg_of_mul_nonneg_right (by linarith only [hu,hf]) hd
  have he : |wr d 1 x| = F d x := by rw [← abs_of_nonneg hg,F,abs_neg]
  rw [he]
  linarith only [hf,hx]

/-- The prime p-2 can be active. Keeping the denominator in its rows
    gives a leading constant below one even at p=7. -/
theorem neighbor {b u v : ℤ} {d p : ℕ} (hd : d.Prime) (he : d+2=p)
    (hp : 7 ≤ p) (hb : 200*(p:ℤ) ≤ b) (hu : 3*|u| ≤ b) (hv : 3*|v| ≤ b) :
    20*(p:ℤ)*|pair b d u v| ≤ 19*b^(p-1) := by
  have hb0 : 0 < b := by omega
  have hd0 : 0 < (d:ℤ) := by omega
  have ha : (d:ℤ)*|pair b d u v| ≤ (|u|+|v|)*(b+1)^d := by
    have h₁ := (row_scaled hd (show 1≤b by omega)).trans
      (pow_le_pow_left₀ hb0.le (show b≤b+1 by omega) d)
    have h₂ := row_scaled hd (show 1≤b+1 by omega)
    simp only [pair,row,if_neg (show d≠2 by omega)]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) hd0.le).trans
    rw [abs_mul u,abs_mul v]
    linarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg u),
      mul_le_mul_of_nonneg_left h₂ (abs_nonneg v)]
  have h₃ : 300*(d:ℤ)*|pair b d u v| ≤ 202*b^(p-1) := by
    have h₁ := mul_le_mul_of_nonneg_right (show 3*(|u|+|v|) ≤ 2*b by omega)
      (by positivity : 0 ≤ (b+1)^d)
    have h₂ := mul_le_mul_of_nonneg_left (near_power_bound hb0
      (show 200*(d:ℤ) ≤ b by omega)) hb0.le
    rw [show p-1=d+1 by omega,pow_succ]
    linarith only [ha,h₁,h₂]
  have h₄ := mul_le_mul_of_nonneg_right (show 5*(p:ℤ) ≤ 7*d by omega)
    (abs_nonneg (pair b d u v))
  linarith only [h₃,h₄,show 0 ≤ b^(p-1) by positivity]

theorem lower_contribution {b H : ℤ} {s : Finset ℕ} {u v : ℕ → ℤ} {p : ℕ}
    (hp : p.Prime) (hp7 : 7 ≤ p) (hs : Active s u v H)
    (hl : ∀ i ∈ s, i < p) (hH : 0 ≤ H) (hh : 3*H ≤ b) (hb : 200*(p:ℤ) ≤ b) :
    20*(p:ℤ)*|total b s u v| ≤ 19*b^(p-1) + 80*(p:ℤ)^2*b^(p-2) := by
  have hb0 : 0 < b := by omega
  have h₁ := low_rows (p:=p) (d:=p-3) (b:=b) (s:=s.erase (p-2)) (u:=u) (v:=v)
    (fun i hi => hs i (mem_erase.mp hi).2) (by omega) (by omega)
  have h₂ : ∀ i ∈ s.erase (p-2), i ≤ p-3 := by
    intro i hi
    obtain ⟨hne,hmem⟩ := mem_erase.mp hi
    have hi' := hl i hmem
    have hk := hp.eq_two_or_odd.resolve_left (by omega)
    rcases (hs i hmem).1.eq_two_or_odd with hi2|hl' <;> omega
  have h₃ := h₁ h₂ hH (by omega)
  have h₄ : 20*(p:ℤ)*|total b (s.erase (p-2)) u v| ≤ 80*(p:ℤ)^2*b^(p-2) := by
    have hz := mul_le_mul_of_nonneg_right (show H ≤ b by omega)
      (show 0 ≤ 4*(p:ℤ)*b^(p-3) by positivity)
    have hx : |total b (s.erase (p-2)) u v| ≤ 4*p*b^(p-2) := by
      rw [show b^(p-2)=b^(p-3)*b by rw [←pow_succ,show p-3+1=p-2 by omega]]
      linarith only [h₃,hz]
    linarith only [mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 20*(p:ℤ))]
  by_cases hmem : p-2 ∈ s
  · obtain ⟨hpr,_,hu,hv⟩ := hs (p-2) hmem
    have hw := neighbor hpr (show p-2+2=p by omega) hp7 hb
      (show 3*|u (p-2)| ≤ b by omega) (show 3*|v (p-2)| ≤ b by omega)
    have he : total b s u v = total b (s.erase (p-2)) u v +
        pair b (p-2) (u (p-2)) (v (p-2)) := (sum_erase_add s _ hmem).symm
    rw [he]
    apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (by positivity : 0 ≤ 20*(p:ℤ))).trans
    linarith only [hw,h₄]
  · rw [erase_eq_of_notMem hmem] at h₄
    exact h₄.trans (le_add_of_nonneg_left (by positivity))

/-- With cubic smoothness at the largest active prime, every linear-budget
    combination using an index above 5 exceeds the product in magnitude. -/
theorem exclude_large {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ} {p : ℕ}
    (hs : Active s u v H) (hp : p ∈ s) (hp7 : 7 ≤ p)
    (hl : ∀ i ∈ s, i ≤ p) (hd : (p:ℤ) ∣ b*(b+1))
    (hbig : (8*(p:ℤ))^3 < b) (hh : 3*H ≤ b) :
    b*(b+1) < |total b s u v| := by
  obtain ⟨hpr,hn,hu,hv⟩ := hs p hp
  have hp' : 7 ≤ (p:ℤ) := by omega
  have h₁ : (p:ℤ)^2 ≤ (p:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
  have h₂ : (p:ℤ) ≤ (p:ℤ)^2 := le_self_pow₀ (by omega) (by decide)
  have hb : 200*(p:ℤ) ≤ b := by linarith only [hbig,h₁,h₂,hp']
  have hb0 : 0 < b := by omega
  have hv' : 3*|v p| ≤ b := by omega
  have ht := first_large hpr hp7 (by omega) hbig hd hn hv'
  have hlow := lower_contribution (s:=s.erase p) (u:=u) (v:=v) hpr hp7
    (fun i hi => hs i (mem_erase.mp hi).2)
    (fun i hi => lt_of_le_of_ne (hl i (mem_erase.mp hi).2) (mem_erase.mp hi).1)
    ((abs_nonneg _).trans hu) hh hb
  by_contra! hw
  have he : total b s u v - total b (s.erase p) u v = pair b p (u p) (v p) := by
    unfold total
    rw [← sum_erase_add s _ hp,add_sub_cancel_left]
  have hsub := abs_sub (total b s u v) (total b (s.erase p) u v)
  rw [he] at hsub
  have h₃ := mul_le_mul_of_nonneg_left (hsub.trans (add_le_add hw (le_refl _)))
    (show 0 ≤ (p:ℤ) by omega)
  have ha := abs_add_le (-(p:ℤ)*pair b p (u p) (v p)+b*u p) ((b+1)*v p)
  have h₀ := abs_add_le (-(p:ℤ)*pair b p (u p) (v p)) (b*u p)
  rw [abs_mul (b+1),abs_of_pos (by omega : 0<b+1)] at ha
  rw [abs_mul,abs_neg,abs_of_pos (by omega : 0<(p:ℤ)),abs_mul,abs_of_pos hb0] at h₀
  have hb2 : b^2 ≤ b^(p-2) := pow_le_pow_right₀ hb0 (by omega)
  have hb3 : b*(b+1) ≤ 2*b^(p-2) := by nlinarith only [hb2, hb0]
  have hu1 : b*|u p| ≤ b^(p-2) := by
    have := mul_le_mul_of_nonneg_left (show |u p| ≤ b by omega) hb0.le
    linarith only [this,hb2]
  have hv1 : (b+1)*|v p| ≤ 2*b^(p-2) :=
    (mul_le_mul_of_nonneg_left (show |v p| ≤ b by omega)
      (show 0 ≤ b+1 by omega)).trans (by linarith only [hb3])
  have hcost : 400*(p:ℤ)^2+200*p+300 ≤ b := by
    linarith only [hbig,h₁,h₂,hp',show 7*(p:ℤ) ≤ (p:ℤ)^2 by nlinarith,show 49 ≤ (p:ℤ)^2 by nlinarith]
  have hslack := mul_le_mul_of_nonneg_right hcost (show 0 ≤ b^(p-2) by positivity)
  have heq : b*b^(p-2) = b^(p-1) := by rw [← pow_succ',show p-2+1=p-1 by omega]
  linarith only [ht,hlow,h₃,ha,h₀,hu1,hv1,hslack,heq,
    mul_le_mul_of_nonneg_left hb3 (show 0 ≤ (p:ℤ) by omega)]

#print axioms near_power_bound
#print axioms row_scaled
#print axioms neighbor
#print axioms lower_contribution
#print axioms exclude_large
end Tier0.FermatRows.Height.Pade
