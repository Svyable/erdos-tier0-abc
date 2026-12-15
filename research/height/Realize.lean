import ExactSpan
import Range
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

namespace Tier0.FermatRows.Height.Pade
open Finset

def Rep (c : ℕ) (H w : ℤ) : Prop :=
  ∃ (s : Finset ℕ) (u v : ℕ → ℤ), Active s u v H ∧
    (∀ p ∈ s, p ∣ (c-1)*c) ∧ total (↑(c-1):ℤ) s u v = w

def radical (c : ℕ) := ∏ p ∈ ((c-1)*c).primeFactors, p

theorem expand {c : ℕ} (hc : 1<c) {w : ℤ}
    (hw : w ∈ lattice (fun p => p ∈ ((c-1)*c).primeFactors) 1 (c-1) c) :
    ∃ u v : ℕ → ℤ, total (↑(c-1):ℤ) ((c-1)*c).primeFactors u v = w := by
  let b := (↑(c-1):ℤ)
  have he : b+1 = ↑c := by unfold b; omega
  let s := ((c-1)*c).primeFactors
  change w ∈ Submodule.span ℤ _ at hw
  change ∃ u v : ℕ → ℤ, total b s u v = w
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p,_,hp,hz⟩ := hz
    have hp' : p ∈ s := hp
    rcases hz with rfl|rfl
    · refine ⟨fun i => if i=p then 1 else 0,fun _ => 0,?_⟩
      unfold total
      rw [sum_eq_single_of_mem p hp']
      · simp [pair,he]; rfl
      · intro i _ hi
        simp [pair,hi]
    · refine ⟨fun _ => 0,fun i => if i=p then 1 else 0,?_⟩
      unfold total
      rw [sum_eq_single_of_mem p hp']
      · simp [pair,he]; rfl
      · intro i _ hi
        simp [pair,hi]
  | zero => exact ⟨fun _ => 0,fun _ => 0,by simp [total,pair]⟩
  | add x y _ _ hx hy =>
    obtain ⟨u,v,rfl⟩ := hx
    obtain ⟨u',v',rfl⟩ := hy
    refine ⟨fun i => u i+u' i,fun i => v i+v' i,?_⟩
    unfold total
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold pair
    ring
  | smul a x _ hx =>
    obtain ⟨u,v,rfl⟩ := hx
    refine ⟨fun i => a*u i,fun i => a*v i,?_⟩
    unfold total
    rw [smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    unfold pair
    ring

theorem realize {c : ℕ} (hc : 1<c) (he : 2 ∣ c) :
    ∃ H w : ℤ, Rep c H w ∧ 0 < w ∧ (radical c:ℤ)*w = ↑((c-1)*c) := by
  let t := (c-1)*c
  let s := t.primeFactors
  let P : ℕ → Prop := fun p => p ∈ s
  have ht : 0 < t := Nat.mul_pos (by omega) (by omega)
  have hp : P 2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dvd_mul_of_dvd_right he _,ht.ne'⟩
  have hmem := least_mem (Or.inl hp) (Nat.coprime_one_left (c-1)) (show 1+(c-1)=c by omega)
  rw [one_mul] at hmem
  obtain ⟨u,v,hu⟩ := expand hc hmem
  let S := s.filter (fun i => u i ≠ 0 ∨ v i ≠ 0)
  let H := ∑ i ∈ S, (|u i|+|v i|)
  have heq : (radical c:ℤ)*(least P t:ℤ) = ↑t := by
    have hcst : cost P t = radical c := by
      have heq : support P t = t.primeFactors := by
        unfold support
        ext i
        simp only [mem_filter]
        exact ⟨And.left, fun h => ⟨h,h⟩⟩
      exact congrArg (fun s : Finset ℕ => ∏ p ∈ s, p) heq
    rw [← hcst,← Nat.cast_mul,cost_mul_least]
  have hw : 0 < (least P t:ℤ) := by
    have hz : 0 < (t:ℤ) := by exact_mod_cast ht
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (radical c:ℤ) by positivity) h
    omega
  refine ⟨H,least P t,⟨S,u,v,?_,?_,?_⟩,hw,heq⟩
  · intro p h
    obtain ⟨hp',hn⟩ := mem_filter.mp h
    have hl : |u p|+|v p| ≤ H :=
      single_le_sum (f:=fun i => |u i|+|v i|) (fun _ _ => by positivity) h
    exact ⟨Nat.prime_of_mem_primeFactors hp',hn,by linarith [abs_nonneg (v p)],
      by linarith [abs_nonneg (u p)]⟩
  · exact fun i hi => Nat.dvd_of_mem_primeFactors (mem_filter.mp hi).1
  · refine Eq.trans ?_ hu
    apply sum_subset (filter_subset _ _)
    intro i hi hn
    have hh : ¬(u i ≠ 0 ∨ v i ≠ 0) := fun h => hn (mem_filter.mpr ⟨hi,h⟩)
    push Not at hh
    simp [pair,hh.1,hh.2]

theorem clear_small {s : Finset ℕ} {u v : ℕ → ℤ} {H b : ℤ} {B : ℕ}
    (hs : Active s u v H) (h : ∀ i ∈ s, i ≤ B) :
    b*(b+1) ∣ (B.factorial:ℤ)*total b s u v := by
  unfold total
  rw [mul_sum]
  apply dvd_sum
  intro p hp
  have hp' := (hs p hp).1
  have hd : (p:ℤ) ∣ (B.factorial:ℤ) := by
    exact_mod_cast Nat.dvd_factorial hp'.pos (h p hp)
  obtain ⟨k,hk⟩ := hd
  obtain ⟨x,hx,_⟩ := row_factor hp'
    (show (b+1) ∣ 1+b ∨ (b+1) ∣ 1-b by left; rw [add_comm])
  obtain ⟨y,hy,_⟩ := row_factor hp'
    (show b ∣ 1+(b+1) ∨ b ∣ 1-(b+1) by right; simp)
  refine ⟨k*(u p*x + v p*y),?_⟩
  rw [hk,pair]
  linear_combination k*(u p)*hx + k*(v p)*hy

#print axioms expand
#print axioms realize
#print axioms clear_small
end Tier0.FermatRows.Height.Pade
