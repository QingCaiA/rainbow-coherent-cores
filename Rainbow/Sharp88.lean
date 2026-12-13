import Rainbow.Escape88
import Rainbow.Threshold88

namespace Rainbow.Core88
open Finset Canopy Filter
open scoped Classical

namespace Ladder

theorem large (n) : n + 2 ≤ (sites n).card := by
  have sub : (range (2*n+2)).image (fun i => node i 0) ⊆ sites n := by
    intro x hx
    obtain ⟨i,h,rfl⟩ := mem_image.mp hx
    exact (out (show i ≤ 2*n+1 by have := mem_range.mp h;omega)).1
  have u := card_le_card sub
  rw [card_image_of_injective _ (by intro i j h;simp only [node] at h;omega),card_range] at u
  omega

theorem missed {n} (hn : 2 ≤ n) : ¬ Link84.Reject edge (sites n) := by
  rintro ⟨a,_,⟨z,hz,ne,nz,p⟩|c⟩
  · exact no_test ⟨hz,ne,nz⟩ p
  exact no_conflict hn a c

theorem family {n} (hn : 2 ≤ n) :
    n + 2 ≤ (sites n).card ∧ Link84.Feedback edge (sites n) 0 ∧
    ¬ Link84.Reject edge (sites n) ∧ Jam edge (sites n) ∧
    (core edge (sites n)).Nonempty ∧ FiveFourths (sites n) edge := by
  have fb : Link84.Feedback edge (sites n) 0 := ⟨apex n,forest n⟩
  have jam := blocked (show 1 ≤ n by omega)
  have bad := jam_blocks sym loop jam
  exact ⟨large n,fb,missed hn,jam,bad,exact_order sym loop ((by omega : 2 ≤ n+2).trans
    (large n)) fb bad⟩

end Ladder

/-- Even if all graphs already rejected in the previous round are exempt. -/
def Enforce (k N : ℕ) (exempt : Bool) :=
  ∀ n ≥ N, ∀ w : Fin k → ℕ, (∑ i,w i) = n.choose 2 →
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (W : Type) [LinearOrder W] (X : Finset W) (G : W → W → Prop),
        (exempt = true → ¬ Link84.Reject G X) → Graph.Copy c X G → core G X = ∅

theorem sharp (exempt : Bool) :
    ∃ L : ℕ, 0 < L ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
      IsLeast {n | Enforce k n exempt} N ∧
      rate k < (L:ℝ)*N ∧ (N:ℝ) ≤ (multiplier+1:ℕ)*rate k := by
  obtain ⟨_,_,miss,_,bad,L,pos,lo⟩ := Ladder.family (by decide : 2 ≤ 2)
  refine ⟨L,pos,?_⟩
  filter_upwards [lo,eventually_ge_atTop 65536] with k low hk
  obtain ⟨N,m,l,_⟩ := low
  have up : Enforce k ⌈multiplier*rate k⌉₊ exempt := by
    intro n hn w hw
    obtain ⟨c,sc,r⟩ := simultaneous (n := n) hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
    exact ⟨c,sc,fun W _ X G _ => r W X G⟩
  have ex : ∃ n, Enforce k n exempt := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,l.trans_le ?_,?_⟩
  · have v : Graph.Universal (Ladder.sites 2) Ladder.edge k (Nat.find ex) := by
      intro n hn w hw
      obtain ⟨c,g,t⟩ := Nat.find_spec ex n hn w hw
      exact ⟨c,g.1,g.2,fun cp => bad.ne_empty (t ℕ _ _ (fun _ => miss) cp)⟩
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (m.2 v)) (by positivity)
  have one : 1 ≤ rate k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have h : (Nat.find ex:ℝ) ≤ ↑⌈multiplier*rate k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ multiplier*rate k)
  push_cast
  linarith only [h,ht,one]

end Rainbow.Core88
