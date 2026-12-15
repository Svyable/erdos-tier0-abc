import Gap
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
set_option warningAsError true
namespace Tier0.FermatRows.Height
open Finset

def total (b : ℤ) (s : Finset ℕ) (u v : ℕ → ℤ) :=
  ∑ p ∈ s, pair b p (u p) (v p)

/-- The support lists distinct active indices. Both orientations may be used. -/
def Active (s : Finset ℕ) (u v : ℕ → ℤ) (H : ℤ) : Prop :=
  ∀ p ∈ s, p.Prime ∧ (u p ≠ 0 ∨ v p ≠ 0) ∧ |u p| ≤ H ∧ |v p| ≤ H

theorem wr_bound {q : ℕ} (hq : q.Prime) {x : ℤ} (hx : 1 ≤ x) :
    |wr q 1 x| ≤ x^q := by
  have h := clear_F hq x
  have hq1 : 1 ≤ (q:ℤ) := by exact_mod_cast hq.one_lt.le
  have hu : x ≤ x^q := le_self_pow₀ hx hq.ne_zero
  have hf : 0 ≤ F q x := nonneg_of_mul_nonneg_right (by linarith only [hu,h])
    (by omega : 0 < (q:ℤ))
  have he : |wr q 1 x| = F q x := by
    rw [← abs_of_nonneg hf,F,abs_neg]
  rw [he]
  linarith only [h,hx,mul_le_mul_of_nonneg_right hq1 hf]

theorem lower_row {x y b : ℤ} {p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hq : q.Prime) (hqp : q < p) (hb : 1 ≤ b) (hx : 1 ≤ x) (hxb : x ≤ b+1)
    (hy : 1 ≤ y) (hyb : y ≤ b+1) :
    |row q 1 x y| ≤ (b+1)^(p-2) := by
  have hw := (wr_bound hq hx).trans (pow_le_pow_left₀ (by omega) hxb q)
  by_cases he : q = 2
  · rw [row,if_pos he,abs_mul,abs_of_nonneg (by omega : 0 ≤ y)]
    apply (mul_le_mul hyb hw (abs_nonneg _) (by omega)).trans
    rw [← pow_succ']
    exact pow_le_pow_right₀ (by omega) (by omega)
  · rw [row,if_neg he]
    have := hp.eq_two_or_odd
    have := hq.eq_two_or_odd
    exact hw.trans (pow_le_pow_right₀ (by omega) (by omega))

theorem lower_sum {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ} {p : ℕ}
    (hs : Active s u v H) (hp : p.Prime) (hp5 : 5 ≤ p)
    (hlt : ∀ q ∈ s, q < p) (hH : 1 ≤ H) (hb : 16*(p:ℤ)*H ≤ b) :
    4 * |total b s u v| ≤ b^(p-1) := by
  have hpH := mul_le_mul_of_nonneg_left hH (by omega : 0 ≤ (p:ℤ))
  have hb1 : 1 ≤ b := by linarith
  have hc : (s.card:ℤ) ≤ p := by
    exact_mod_cast (card_le_card (show s ⊆ range p from
      fun q hq => mem_range.mpr (hlt q hq))).trans_eq (card_range p)
  have hw : ∀ q ∈ s, |pair b q (u q) (v q)| ≤ 2*H*(b+1)^(p-2) := by
    intro q hq
    obtain ⟨hq',_,hu,hv⟩ := hs q hq
    have h₁ := lower_row hp hp5 hq' (hlt q hq) hb1 hb1
      (by omega : b ≤ b+1) (by omega : 1 ≤ b+1) (le_refl _)
    have h₂ := lower_row hp hp5 hq' (hlt q hq) hb1
      (by omega : 1 ≤ b+1) (le_refl _) hb1 (by omega)
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    have hu' := mul_le_mul hu h₁ (abs_nonneg _) (by omega)
    have hv' := mul_le_mul hv h₂ (abs_nonneg _) (by omega)
    linarith only [hu',hv']
  have htot := (abs_sum_le_sum_abs _ s).trans (sum_le_card_nsmul _ _ _ hw)
  rw [nsmul_eq_mul] at htot
  have hb2 : 2*(p:ℤ) ≤ b := by linarith
  have hctrl := power_control hb1 (by omega : 2*((p-2:ℕ):ℤ) ≤ b)
  have hpos : 0 ≤ H := by omega
  have hc' := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*H*(b+1)^(p-2))
  have ht := mul_le_mul_of_nonneg_left hctrl (by positivity : 0 ≤ 2*(p:ℤ)*H)
  have hm := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ b^(p-2))
  have he : b^(p-1) = b*b^(p-2) := by rw [← pow_succ',show p-2+1=p-1 by omega]
  unfold total
  rw [he]
  linarith only [htot,hc',ht,hm]

theorem small_primes {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ}
    (hs : Active s u v H) (h : ∀ q ∈ s, q < 5) :
    b*(b+1) ∣ 6*total b s u v := by
  unfold total
  rw [mul_sum]
  apply dvd_sum
  intro q hq
  have hp := (hs q hq).1
  have hq5 := h q hq
  have hq2 := hp.two_le
  have ho := hp.eq_two_or_odd
  have hd : (q:ℤ) ∣ 6 := by
    rcases (show q = 2 ∨ q = 3 by omega) with rfl|rfl <;> norm_num
  obtain ⟨k,hk⟩ := hd
  obtain ⟨x,hx,_⟩ := row_factor hp
    (show (b+1) ∣ 1+b ∨ (b+1) ∣ 1-b by left; rw [add_comm])
  obtain ⟨y,hy,_⟩ := row_factor hp
    (show b ∣ 1+(b+1) ∨ b ∣ 1-(b+1) by right; simp)
  refine ⟨k*(u q*x + v q*y),?_⟩
  rw [hk,pair]
  linear_combination k*(u q)*hx + k*(v q)*hy

/-- Every nonzero combination below bc/6 must spend large coefficients
    or a large prime index. There is no cap on the number of rows. -/
theorem height_or_index {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ}
    (hs : Active s u v H) (hH : 1 ≤ H) (hb : 1 ≤ b)
    (hne : total b s u v ≠ 0) (hshort : 6*|total b s u v| < b*(b+1)) :
    ∃ p ∈ s, 5 ≤ p ∧ b < 16*(p:ℤ)*H := by
  have hex : ∃ p ∈ s, 5 ≤ p := by
    by_contra! h
    have hd := small_primes (b:=b) hs h
    have ht : b*(b+1) ≤ |6*total b s u v| := Int.le_of_dvd
      (abs_pos.mpr (mul_ne_zero (by decide) hne)) ((dvd_abs _ _).mpr hd)
    rw [abs_mul,abs_of_pos (by decide : (0:ℤ)<6)] at ht
    exact (not_lt.mpr ht) hshort
  obtain ⟨r,hr,hr5⟩ := hex
  let p := s.max' ⟨r,hr⟩
  have hp : p ∈ s := max'_mem s _
  have hp5 : 5 ≤ p := hr5.trans (le_max' s r hr)
  refine ⟨p,hp,hp5,?_⟩
  by_contra! hbig
  obtain ⟨hp',hn,_,hv⟩ := hs p hp
  have htop := top_pair hp' hp5 hH hbig hv hn
  have hlow := lower_sum (s:=s.erase p) (u:=u) (v:=v)
    (fun q hq => hs q (mem_erase.mp hq).2) hp' hp5
    (fun q hq => lt_of_le_of_ne (le_max' s q (mem_erase.mp hq).2) (mem_erase.mp hq).1)
    hH hbig
  have he : total b s u v - total b (s.erase p) u v = pair b p (u p) (v p) := by
    unfold total
    rw [← sum_erase_add s _ hp,add_sub_cancel_left]
  have ht := abs_sub (total b s u v) (total b (s.erase p) u v)
  rw [he] at ht
  have hb2 : 2 ≤ b := by linarith [mul_le_mul_of_nonneg_left hH (by omega : 0 ≤ (p:ℤ))]
  have hpow : b^2 ≤ b^(p-1) := pow_le_pow_right₀ hb (by omega)
  have hquad : 2*b ≤ b^2 := by nlinarith
  linarith only [hpow,hquad,ht,hlow,htop,hshort]
#print axioms wr_bound
#print axioms lower_row
#print axioms lower_sum
#print axioms small_primes
#print axioms height_or_index
end Tier0.FermatRows.Height
