import PadeBounds
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000

namespace Tier0.FermatRows.Height.Pade
open Finset

theorem budget {p m a : ℕ} {b u v : ℤ} (hp : p.Prime) (hb : 2*(p:ℤ) ≤ b)
    (hm : m ≤ a) (ha : a ≤ m+1) (hap : a ≤ p)
    (hv : |v| ≤ b^m)
    (he : |-(p:ℤ)*pair b p u v+b*u+(b+1)*v| * b^(m+2) ≤ (8*(p:ℤ))^2*b^p)
    (hbig : (8*(p:ℤ))^(2*m+6) < b) :
    |q b p a| * |-(p:ℤ)*pair b p u v+b*u+(b+1)*v| + |v| * |err b p a| < b^p := by
  have hp2 := hp.two_le
  have hb1 : 1 ≤ b := by omega
  have hb0 : 0 < b := by omega
  let k : ℤ := 8*p
  have hk : 8 ≤ k := by unfold k; omega
  have hk1 : 1 ≤ k := by omega
  have hk0 : 0 < k := by omega
  let E := |-(p:ℤ)*pair b p u v+b*u+(b+1)*v|
  have he' : E*b^(m+2) ≤ k^2*b^p := he
  have hq : |q b p a| ≤ k^(m+1)*b^(m+1) := by
    have h := denom_bound hb1 (by omega : 1 ≤ p) a hap
    rw [mul_pow] at h
    exact h.trans (mul_le_mul (pow_le_pow_right₀ hk1 ha)
      (pow_le_pow_right₀ hb1 ha) (by positivity) (by positivity))
  have h₁ : b*(|q b p a| * E) ≤ k^(2*m+3)*b^p := by
    calc
      _ ≤ b*((k^(m+1)*b^(m+1))*E) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (abs_nonneg _)) hb0.le
      _ = k^(m+1)*(E*b^(m+2)) := by rw [pow_succ b (m+1)]; ring
      _ ≤ k^(m+1)*(k^2*b^p) := mul_le_mul_of_nonneg_left he' (by positivity)
      _ = k^(m+1+2)*b^p := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hk1 (by omega)) (by positivity)
  have h₂ : b*(|v| * |err b p a|) ≤ k^(2*m+3)*(2*b^p) := by
    have h₃ : b*|v| ≤ (b+1)^(a+1) := by
      apply (mul_le_mul_of_nonneg_left hv hb0.le).trans
      rw [← pow_succ']
      exact (pow_le_pow_right₀ hb1 (Nat.succ_le_succ hm)).trans
        (pow_le_pow_left₀ hb0.le (by omega) _)
    have h₄ : ((p:ℤ)+a+1)^(2*a+1) ≤ k^(2*m+3) :=
      (pow_le_pow_left₀ (by positivity) (show (p:ℤ)+a+1 ≤ k by unfold k; omega) _).trans
      (pow_le_pow_right₀ hk1 (by omega))
    rw [← mul_assoc, mul_comm (b*|v|)]
    exact (mul_le_mul_of_nonneg_left h₃ (abs_nonneg _)).trans
      ((error_bound hb1 p a).trans (mul_le_mul h₄ (power_control hb1 hb)
        (by positivity) (by positivity)))
  have h₅ : 3*k^(2*m+3) < b := by
    apply lt_of_le_of_lt _ hbig
    change _ ≤ k^(2*m+6)
    rw [show 2*m+6=2*m+3+3 by omega,pow_add k (2*m+3) 3,mul_comm (k^_) (k^3)]
    exact mul_le_mul_of_nonneg_right
      ((by omega : 3 ≤ k).trans (le_self_pow₀ hk1 (by decide : 3 ≠ 0))) (by positivity)
  have h₆ := mul_lt_mul_of_pos_right h₅ (by positivity : 0 < b^p)
  change |q b p a| * E + |v| * |err b p a| < b^p
  apply lt_of_mul_lt_mul_left _ hb0.le
  linarith only [h₁,h₂,h₆]

theorem large_pair {p m : ℕ} {b u v : ℤ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m < p) (hb : 2*(p:ℤ) ≤ b) (hbig : (8*(p:ℤ))^(2*m+6) < b)
    (hn : u ≠ 0 ∨ v ≠ 0) (hv : |v| ≤ b^m) :
    (8*(p:ℤ))^2*b^p < |-(p:ℤ)*pair b p u v+b*u+(b+1)*v| * b^(m+2) := by
  have hp' := hp.two_le
  by_contra! he
  rcases pair_separation (by omega : 0<b) hp hp2 hn (independent b p m hm) with h|h
  · exact (not_lt.mpr h) (budget hp hb (le_refl m) (by omega) hm.le hv he hbig)
  · exact (not_lt.mpr h) (budget hp hb (Nat.le_succ m) (le_refl _) hm hv he hbig)

theorem low_rows {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ} {p d : ℕ}
    (hs : Active s u v H) (hd : 3 ≤ d) (hdp : d < p)
    (hlt : ∀ i ∈ s, i ≤ d) (hH : 0 ≤ H) (hb : 2*(p:ℤ) ≤ b) :
    |total b s u v| ≤ 4*p*H*b^d := by
  have hb1 : 1 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hc : (s.card:ℤ) ≤ p := by
    exact_mod_cast (card_le_card (show s ⊆ range p from
      fun i hi => mem_range.mpr ((hlt i hi).trans_lt hdp))).trans_eq (card_range p)
  have hr {i : ℕ} (hi : i ∈ s) {x y : ℤ} (hx : 1 ≤ x) (hx' : x ≤ b+1)
      (hy : 1 ≤ y) (hy' : y ≤ b+1) : |row i 1 x y| ≤ (b+1)^d := by
    have hw := (wr_bound (hs i hi).1 hx).trans (pow_le_pow_left₀ (by omega) hx' i)
    by_cases he : i = 2
    · rw [row,if_pos he,abs_mul,abs_of_nonneg (by omega : 0 ≤ y)]
      apply (mul_le_mul hy' hw (abs_nonneg _) (by omega)).trans
      rw [← pow_succ']
      exact pow_le_pow_right₀ (by omega) (by omega)
    · rw [row,if_neg he]
      exact hw.trans (pow_le_pow_right₀ (by omega) (hlt i hi))
  have hw : ∀ i ∈ s, |pair b i (u i) (v i)| ≤ 2*H*(b+1)^d := by
    intro i hi
    obtain ⟨_,_,hu,hv⟩ := hs i hi
    have h₁ := hr hi hb1 (by omega) (show 1 ≤ b+1 by omega) le_rfl
    have h₂ := hr hi (show 1 ≤ b+1 by omega) le_rfl hb1 (by omega)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    linarith only [mul_le_mul hu h₁ (abs_nonneg _) hH, mul_le_mul hv h₂ (abs_nonneg _) hH]
  have htot := (abs_sum_le_sum_abs _ s).trans (sum_le_card_nsmul _ _ _ hw)
  rw [nsmul_eq_mul] at htot
  unfold total
  apply htot.trans
  apply (mul_le_mul hc (mul_le_mul_of_nonneg_left (power_control hb1
    (by omega : 2*(d:ℤ) ≤ b)) (by positivity : 0 ≤ 2*H)) (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem small_pair {p m d : ℕ} {b H u v : ℤ} (hp : 1 ≤ p) (hd : 3 ≤ d)
    (he : d+2*m+2 = p) (hb : 1 ≤ b) (hH : H ≤ b^m)
    (hu : |u| ≤ H) (hv : |v| ≤ H)
    (hw : |pair b p u v| ≤ b*(b+1)+4*p*H*b^d) :
    |-(p:ℤ)*pair b p u v+b*u+(b+1)*v| * b^(m+2) ≤ (8*(p:ℤ))^2*b^p := by
  have hp1 : 1 ≤ (p:ℤ) := by omega
  have hb0 : 0 < b := by omega
  have ha := abs_add_le (-(p:ℤ)*pair b p u v+b*u) ((b+1)*v)
  have h₀ := abs_add_le (-(p:ℤ)*pair b p u v) (b*u)
  rw [abs_mul (b+1), abs_of_pos (by omega : 0<b+1)] at ha
  rw [abs_mul,abs_neg,abs_of_pos (by omega : 0<(p:ℤ)),abs_mul,abs_of_pos hb0] at h₀
  have ht : b*(b+1) ≤ 2*b^(d+m) := by
    have := pow_le_pow_right₀ hb (show 2 ≤ d+m by omega)
    nlinarith
  have hx := mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ 4*(p:ℤ)*b^d)
  have hw' : |pair b p u v| ≤ 6*p*b^(d+m) := by
    have hn := mul_le_mul_of_nonneg_right hp1 (show 0 ≤ b^(d+m) by positivity)
    rw [pow_add] at ht hn ⊢
    linarith only [hw,ht,hx,hn]
  have hy : (b+1)*b^m ≤ 2*b^(d+m) := by
    have hl : b+1 ≤ 2*b^d := by linarith [le_self_pow₀ hb (show d ≠ 0 by omega)]
    rw [pow_add]
    linarith only [mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ b^m)]
  have hz : b*|u| ≤ 2*b^(d+m) :=
    (mul_le_mul (show b ≤ b+1 by omega) (hu.trans hH) (abs_nonneg _) (by omega)).trans hy
  have hz' : (b+1)*|v| ≤ 2*b^(d+m) :=
    (mul_le_mul_of_nonneg_left (hv.trans hH) (by omega : 0 ≤ b+1)).trans hy
  have hp' : 1 ≤ (p:ℤ)^2 := by nlinarith
  have hmain : |-(p:ℤ)*pair b p u v+b*u+(b+1)*v| ≤ (8*(p:ℤ))^2*b^(d+m) := by
    linarith only [ha,h₀,hz,hz',mul_le_mul_of_nonneg_left hw' (by omega : 0 ≤ (p:ℤ)),
      mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ b^(d+m)),
      (show 0 ≤ b^(d+m) by positivity)]
  apply (mul_le_mul_of_nonneg_right hmain (by positivity : 0 ≤ b^(m+2))).trans
  rw [mul_assoc, ← pow_add,show d+m+(m+2)=p by omega]

/-- An isolated largest prime forbids even a zero sum at polynomial height.
    No approximants, size estimates or divisibilities are assumed. -/
theorem gap {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ} {p m : ℕ}
    (hs : Active s u v H) (hp : p ∈ s)
    (hm : 2*m+5 ≤ p) (hgap : ∀ i ∈ s, i ≠ p → i+2*m+2 ≤ p)
    (hbig : (8*(p:ℤ))^(2*m+6) < b) (hH : H ≤ b^m) :
    b*(b+1) < |total b s u v| := by
  obtain ⟨hpr,hn,hu,hv⟩ := hs p hp
  have hpb := le_self_pow₀ (show 1 ≤ 8*(p:ℤ) by omega) (show 2*m+6 ≠ 0 by omega)
  have hb : 2*(p:ℤ) ≤ b := by omega
  let d := p-(2*m+2)
  have hd : 3 ≤ d := by unfold d; omega
  have he : d+2*m+2 = p := by unfold d; omega
  have hl := low_rows (p:=p) (b:=b) (s:=s.erase p) (u:=u) (v:=v)
    (fun i hi => hs i (mem_erase.mp hi).2) hd (by omega)
    (fun i hi => by
      have := hgap i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      omega) ((abs_nonneg _).trans hu) hb
  have ht := abs_sub (total b s u v) (total b (s.erase p) u v)
  have eq : total b s u v - total b (s.erase p) u v = pair b p (u p) (v p) := by
    unfold total
    rw [← sum_erase_add s _ hp,add_sub_cancel_left]
  rw [eq] at ht
  by_contra! hw
  exact (not_lt.mpr (small_pair (by omega : 1 ≤ p) hd he (by omega) hH hu hv
    (ht.trans (add_le_add hw hl)))) (large_pair hpr (by omega) (by omega)
      hb hbig hn (hv.trans hH))

#print axioms budget
#print axioms large_pair
#print axioms low_rows
#print axioms small_pair
#print axioms gap
end Tier0.FermatRows.Height.Pade
