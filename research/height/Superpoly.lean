import Dyadic
import SharpSupport
import SmoothBudget
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

namespace Tier0.FermatRows.Height.Pade
open Finset

def endpoint (n k : ℕ) := (2^n:ℕ)^(2^(k+1))
def cutoff (n m : ℕ) := (2^n:ℕ)^(2^(2*m+2))+2*m+5

theorem endpoint_large {n k : ℕ} (hn : 0<n) :
    2^(k+1) < endpoint n k := by
  have hx : 2 ≤ (2:ℕ)^n := one_lt_pow₀ (by decide : 1 < (2:ℕ)) hn.ne'
  exact Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hx _)

theorem radical_large {n k : ℕ} (hn : 0<n) :
    2^(k+1) < radical (endpoint n k) := by
  obtain ⟨p,hp,hd,hl⟩ := big_factor (k:=k) hn
  have hc := endpoint_large (k:=k) hn
  have hc1 : 1 < endpoint n k := lt_of_le_of_lt (Nat.one_le_pow _ _ (by decide)) hc
  have ht : 0 < (endpoint n k - 1) * endpoint n k := Nat.mul_pos (by omega) (by omega)
  have hmem : p ∈ ((endpoint n k-1)*endpoint n k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,dvd_mul_of_dvd_left hd _,ht.ne'⟩
  refine hl.trans_le (Nat.le_of_dvd ?_ (dvd_prod_of_mem (fun i => i) hmem))
  exact prod_pos (fun i hi => Nat.pos_of_mem_primeFactors hi)

theorem spacing {n k p i m : ℕ} (hn : 0<n) (hp : p.Prime) (hi : i.Prime)
    (hd : p ∣ (endpoint n k-1)*endpoint n k)
    (hd' : i ∣ (endpoint n k-1)*endpoint n k)
    (hl : cutoff n m < p) (hip : i < p) : i+2*m+2 ≤ p := by
  unfold cutoff at hl
  by_cases he : i ≤ (2^n:ℕ)^(2^(2*m+2))
  · omega
  have h₁ := congruent (r:=2*m+2) (k:=k+1) hp hn hd (by omega)
  have h₂ := congruent (r:=2*m+2) (k:=k+1) hi hn hd' (by omega)
  have hi2 := hi.two_le
  have h₃ := Nat.le_of_dvd (show 0 < p-1-(i-1) by omega) (Nat.dvd_sub h₁ h₂)
  have h₄ : 2*m+2 < 2^(2*m+2) := Nat.lt_two_pow_self
  omega

/-- Only finitely many indices, independent of k, can be used at this
    budget if the output is no larger than the product. -/
theorem confined {n k m : ℕ} (hn : 0<n)
    (hsm : ∀ p : ℕ, p.Prime → 2 < p → p ∣ (endpoint n k-1)*endpoint n k →
      (8*(p:ℤ))^(2*m+6) < (↑((endpoint n k-1):ℕ):ℤ))
    {H : ℤ} {s : Finset ℕ} {u v : ℕ → ℤ} (hs : Active s u v H)
    (hd : ∀ p ∈ s, p ∣ (endpoint n k-1)*endpoint n k)
    (hH : H ≤ (↑((endpoint n k-1):ℕ):ℤ)^m)
    (hw : |total (↑((endpoint n k-1):ℕ):ℤ) s u v| ≤
      (↑((endpoint n k-1):ℕ):ℤ)*((↑((endpoint n k-1):ℕ):ℤ)+1)) :
    ∀ p ∈ s, p ≤ cutoff n m := by
  intro i hi
  by_contra! hbad
  let p := s.max' ⟨i,hi⟩
  have hp : p ∈ s := max'_mem s _
  have hl : cutoff n m < p := hbad.trans_le (le_max' s i hi)
  have hm : 2*m+5 ≤ p := by unfold cutoff at hl; omega
  have hgap : ∀ j ∈ s, j ≠ p → j+2*m+2 ≤ p := by
    intro j hj hne
    exact spacing hn (hs p hp).1 (hs j hj).1 (hd p hp) (hd j hj) hl
      (lt_of_le_of_ne (le_max' s j hj) hne)
  exact (not_lt.mpr hw) (gap hs hp hm hgap (hsm p (hs p hp).1 (by omega) (hd p hp)) hH)

def Barrier (c F A : ℕ) : Prop :=
  ∀ H w : ℤ, Rep c H w → H ≤ (c:ℤ)^A → w ≠ 0 →
    (↑((c-1)*c):ℤ) ≤ (F:ℤ)*|w|

theorem smooth_barrier (A : ℕ) :
    ∃ n : ℕ, 0<n ∧ ∃ F : ℕ, 0<F ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Smooth (endpoint n k) ∧ Barrier (endpoint n k) F A := by
  let m := A+1
  obtain ⟨n,hn,d,hs⟩ := smooth_budget (2*m+6) (by omega)
  refine ⟨n,hn,(cutoff n m).factorial,Nat.factorial_pos _,d+A,?_⟩
  intro k hk
  constructor
  · intro p hp hp7 hd
    exact (pow_le_pow_right₀ (show 1 ≤ 8*(p:ℤ) by omega)
      (show 3 ≤ 2*m+6 by omega)).trans_lt (hs (k+1) (by omega) p hp (by omega) hd)
  intro H w hr hh hw
  obtain ⟨s,u,v,ha,hd,rfl⟩ := hr
  let c := endpoint n k
  let b := (↑(c-1):ℤ)
  let W := total b s u v
  let F := (cutoff n m).factorial
  have hc := endpoint_large (k:=k) hn
  have hka : 2^A ≤ (2:ℕ)^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' : (2:ℤ)^A ≤ b := by
    have ht : 2^A ≤ endpoint n k - 1 := by omega
    change (2:ℤ)^A ≤ (↑((endpoint n k-1):ℕ):ℤ)
    exact_mod_cast ht
  have hb : 1 ≤ b := (one_le_pow₀ (by decide : (1:ℤ) ≤ 2)).trans hb'
  have hc' : (c:ℤ) = b+1 := by unfold b; omega
  have hH : H ≤ b^m := by
    apply hh.trans
    change (c:ℤ)^A ≤ b^(A+1)
    apply (pow_le_pow_left₀ (by positivity : (0:ℤ) ≤ c)
      (show (c:ℤ) ≤ b*2 by omega) A).trans
    rw [mul_pow,pow_succ]
    exact mul_le_mul_of_nonneg_left hb' (by positivity)
  have he : (↑((c-1)*c):ℤ) = b*(b+1) := by
    change (↑((c-1)*c):ℤ) = (↑(c-1):ℤ)*(b+1)
    rw [Nat.cast_mul,hc']
  change (↑((c-1)*c):ℤ) ≤ (F:ℤ)*|W|
  rw [he]
  have hF : 0 < (F:ℤ) := by exact_mod_cast Nat.factorial_pos _
  by_cases ht : |W| ≤ b*(b+1)
  · have hsup := confined (k:=k) (m:=m) hn (hs (k+1) (by omega)) ha hd hH ht
    have hdiv : b*(b+1) ∣ (F:ℤ)*W := clear_small ha hsup
    have hpos : 0 < (F:ℤ)*|W| := mul_pos hF (abs_pos.mpr hw)
    apply Int.le_of_dvd hpos
    rw [← abs_of_pos hF,← abs_mul]
    exact (dvd_abs _ _).mpr hdiv
  · exact (le_of_not_ge ht).trans (le_mul_of_one_le_left (abs_nonneg _) (by omega))

theorem polynomial_barrier (A : ℕ) :
    ∃ n : ℕ, 0<n ∧ ∃ F : ℕ, 0<F ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      Barrier (endpoint n k) F A := by
  obtain ⟨n,hn,F,hF,d,h⟩ := smooth_barrier A
  exact ⟨n,hn,F,hF,d,fun k hk => (h k hk).2⟩

theorem least_value {c : ℕ} (hc : 1<c) {w : ℤ}
    (he : (radical c:ℤ)*w = ↑((c-1)*c))
    {y H : ℤ} (hr : Rep c H y) (hy : y ≠ 0) : w ≤ |y| := by
  obtain ⟨s,u,v,hs,hd,rfl⟩ := hr
  let b := (↑(c-1):ℤ)
  have hc' : b+1 = (c:ℤ) := by unfold b; omega
  have ht : 0 < (c-1)*c := Nat.mul_pos (by omega) (by omega)
  have hh : (0:ℤ) < radical c := by
    exact_mod_cast (show 0 < radical c from prod_pos (fun _ hi => Nat.pos_of_mem_primeFactors hi))
  have hdiv : b*(b+1) ∣ (radical c:ℤ)*total b s u v := by
    unfold total
    rw [mul_sum]
    apply dvd_sum
    intro p hp
    have hp' := (hs p hp).1
    have hpd : p ∣ radical c := dvd_prod_of_mem (fun i => i)
      (show p ∈ ((c-1)*c).primeFactors from Nat.mem_primeFactors.mpr ⟨hp',hd p hp,ht.ne'⟩)
    obtain ⟨k,hk⟩ := Int.natCast_dvd_natCast.mpr hpd
    obtain ⟨x,hx,_⟩ := row_factor hp'
      (show (b+1) ∣ 1+b ∨ (b+1) ∣ 1-b by left; rw [add_comm])
    obtain ⟨z,hz,_⟩ := row_factor hp'
      (show b ∣ 1+(b+1) ∨ b ∣ 1-(b+1) by right; simp)
    refine ⟨k*(u p*x+v p*z),?_⟩
    rw [hk,pair]
    linear_combination k*(u p)*hx + k*(v p)*hz
  have he' : (radical c:ℤ)*w = b*(b+1) := by
    rw [he,hc']
    exact Nat.cast_mul (c-1) c
  rw [← he'] at hdiv
  have hz : 0 < (radical c:ℤ)*|total b s u v| := mul_pos hh (abs_pos.mpr hy)
  have hle : (radical c:ℤ)*w ≤ (radical c:ℤ)*|total b s u v| := by
    apply Int.le_of_dvd hz
    rw [← abs_of_pos hh,← abs_mul,abs_of_pos hh]
    exact (dvd_abs _ _).mpr hdiv
  exact le_of_mul_le_mul_left hle hh

/-- Existence, minimality and hardness concern the same value at the same endpoint. -/
def Hard (c A : ℕ) : Prop :=
  1<c ∧ 15 ∣ c-1 ∧ ∃ w : ℤ, 0<w ∧ (radical c:ℤ)*w = ↑((c-1)*c) ∧
    (∃ H : ℤ, Rep c H w) ∧
    (∀ H y : ℤ, Rep c H y → y ≠ 0 → w ≤ |y|) ∧
    ∀ H : ℤ, Rep c H w → (c:ℤ)^A < H

theorem cofinal_sharp (A N : ℕ) : ∃ c : ℕ, N < c ∧ Smooth c ∧ Hard c A := by
  obtain ⟨n,hn,F,hF,d,hbar⟩ := smooth_barrier A
  let k := d+F+N
  let c := endpoint n k
  have hk : k+1 < 2^(k+1) := Nat.lt_two_pow_self
  have hcl : k+1 < c := hk.trans (endpoint_large hn)
  have hc : 1 < c := by omega
  have hR : F < radical c := by
    have hr : k+1 < radical c := hk.trans (radical_large hn)
    unfold k at hr
    omega
  have he : 2 ∣ c := by
    change 2 ∣ (2^n:ℕ)^(2^(k+1))
    exact dvd_pow (dvd_pow (dvd_refl 2) hn.ne') (by positivity)
  obtain ⟨H,w,hrep,hw,heq⟩ := realize hc he
  have h15 : 15 ∣ c-1 := by
    have hk1 : 2 ≤ k+1 := by unfold k; omega
    have h4 : 4 ∣ n*2^(k+1) :=
      dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hk1) n
    change 15 ∣ (2^n:ℕ)^(2^(k+1))-1
    rw [← pow_mul]
    exact Nat.pow_sub_one_dvd_pow_sub_one 2 h4
  have hall := hbar k (by unfold k; omega)
  refine ⟨c,by unfold k at hcl; omega,hall.1,hc,h15,w,hw,heq,⟨H,hrep⟩,?_,?_⟩
  · exact fun _ _ hr hy => least_value hc heq hr hy
  · intro h hr
    by_contra! hh
    have hb : (↑((c-1)*c):ℤ) ≤ (F:ℤ)*|w| :=
      hall.2 h w hr hh hw.ne'
    rw [← heq,abs_of_pos hw] at hb
    exact (not_lt.mpr hb) (mul_lt_mul_of_pos_right (by exact_mod_cast hR : (F:ℤ)<radical c) hw)

theorem cofinal (A N : ℕ) : ∃ c : ℕ, N < c ∧ Hard c A := by
  obtain ⟨c,hc,_,h⟩ := cofinal_sharp A N
  exact ⟨c,hc,h⟩

/-- One strictly increasing sequence, with exponent j at its j-th endpoint. -/
theorem superpolynomial_sharp :
    ∃ C : ℕ → ℕ, StrictMono C ∧ ∀ j : ℕ, Smooth (C j) ∧ Hard (C j) j := by
  have hall : ∀ A N : ℕ, ∃ c : ℕ, N < c ∧ Smooth c ∧ Hard c A := cofinal_sharp
  let f := fun a n => Classical.choose (hall a n)
  have hf (a n : ℕ) : n < f a n ∧ Smooth (f a n) ∧ Hard (f a n) a := Classical.choose_spec (hall a n)
  let C : ℕ → ℕ := Nat.rec (f 0 0) (fun j x => f (j+1) x)
  refine ⟨C,strictMono_nat_of_lt_succ (fun j => (hf (j+1) (C j)).1),?_⟩
  rintro (_|j)
  · exact (hf 0 0).2
  · exact (hf (j+1) (C j)).2

theorem superpolynomial :
    ∃ C : ℕ → ℕ, StrictMono C ∧ ∀ j : ℕ, Hard (C j) j := by
  obtain ⟨C,hm,h⟩ := superpolynomial_sharp
  exact ⟨C,hm,fun j => (h j).2⟩

#print axioms smooth_barrier
#print axioms cofinal_sharp
#print axioms superpolynomial_sharp
#print axioms endpoint_large
#print axioms radical_large
#print axioms spacing
#print axioms confined
#print axioms polynomial_barrier
#print axioms least_value
#print axioms cofinal
#print axioms superpolynomial
end Tier0.FermatRows.Height.Pade
