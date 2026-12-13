import Rainbow.Sharp88
import Rainbow.Scales88
import Rainbow.Ceiling77
import Rainbow.Triangle88
import Rainbow.Orders80

namespace Rainbow.Core88
open Finset Filter Graph
open scoped Classical
variable {W : Type*} [LinearOrder W] {S : Finset W} {G : W → W → Prop} {i j : ℕ}

/-- Only vertex sets, pairs, triples and induced counts occur in these tests. -/
def DenseOK (S : Finset W) (G : W → W → Prop) :=
  ∀ T ⊆ S, 2 ≤ T.card → 4*T.card ≤ twiceEdges G T + 6 → ∃ a, Cone.Centre T G a

noncomputable def Accept (S : Finset W) (G : W → W → Prop) (i : ℕ) : Prop :=
  Nat.casesOn (motive := fun _ => Prop) i (DenseOK S G) (fun r0 =>
    Nat.casesOn (motive := fun _ => Prop) r0 (UniqueToll S G) (fun r1 =>
      Nat.casesOn (motive := fun _ => Prop) r1 (core G S = ∅) (fun r2 =>
        Nat.casesOn (motive := fun _ => Prop) r2 (Crown.Test S G) (fun r3 =>
          Nat.casesOn (motive := fun _ => Prop) r3 (Ports.Pass S G) (fun _ =>
            False)))))

def Cap (S : Finset W) (G : W → W → Prop) (f : ℕ → ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∃ N : ℕ,
    IsLeast {n | Graph.Universal S G k n} N ∧ (N:ℝ) ≤ (D:ℝ)*f k

def Floor (S : Finset W) (G : W → W → Prop) (f : ℕ → ℝ) :=
  ∃ D : ℕ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, Graph.Universal S G k N → f k ≤ (D:ℝ)*N

lemma finite_test (S : Finset W) (G : W → W → Prop) : ∃ i, ¬ Accept S G i := ⟨5,id⟩

noncomputable def score (S : Finset W) (G : W → W → Prop) := Nat.find (finite_test S G)

theorem score_le : score S G ≤ 5 := Nat.find_min' (finite_test S G) (show ¬ Accept S G 5 from id)

theorem passes (h : i < score S G) : Accept S G i :=
  of_not_not (Nat.find_min (finite_test S G) h)

theorem fails : ¬ Accept S G (score S G) := Nat.find_spec (finite_test S G)

omit [LinearOrder W] in
lemma dense_cap (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (bad : ¬ DenseOK S G) : Cap S G Nat.cast := by
  classical
  unfold DenseOK at bad
  push_neg at bad
  obtain ⟨T,s,t,b,n⟩ := bad
  obtain ⟨_,_,p⟩ := Cone.noncone sym loop s t b (by rintro ⟨a,h⟩; exact n a h)
  refine ⟨2,by decide,?_⟩
  filter_upwards [p] with k h
  obtain ⟨N,m,_,u⟩ := h
  exact ⟨N,m,by exact_mod_cast u⟩

omit [LinearOrder W] in
lemma cycle_cap (cy : HasCycle G S) : Cap S G scale := by
  classical
  refine ⟨801,by decide,?_⟩
  filter_upwards [Rainbow.upper,eventually_ge_atTop 1,scale_large.eventually (eventually_ge_atTop 1)]
    with k u hk big
  have p : Graph.Universal S G k ⌈800 * scale k⌉₊ := by
    intro n hn w hw
    obtain ⟨c,sc,m,r⟩ := realize hk (u n ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw)
    refine ⟨c,sc,m,?_⟩
    rintro ⟨f,v,e⟩
    exact part_acyclic (Y := univ) v e Subset.rfl (fun _ _ => mem_univ _) r cy
  have ex : ∃ N, Graph.Universal S G k N := ⟨_,p⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have h : (Nat.find ex:ℝ) ≤ ↑⌈800*scale k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex p)
  norm_num
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 800*scale k)]

theorem ceiling (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : HasCycle G S) (idx : i ≤ 5) (bad : ¬ Accept S G i) : Cap S G (price i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega) with rfl|rfl|rfl|rfl|rfl|rfl
  · exact dense_cap sym loop bad
  · refine ⟨201,by decide,?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa [price] using toll_bound loop bad hk
  · exact ⟨Canopy.multiplier+1,by omega,(eventually_ge_atTop 65536).mono
      (fun _ h => rounded (nonempty_iff_ne_empty.mpr bad) h)⟩
  · exact ⟨131,by decide,by simpa [price,Crown.LowerScale] using (show Crown.LowerScale S G from Crown.reject bad)⟩
  · refine ⟨49153,by decide,?_⟩
    filter_upwards [eventually_ge_atTop 4096] with k hk
    simpa [price] using Ports.bound (X:=S) (G:=G) bad hk
  exact cycle_cap cy

theorem envelope (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : HasCycle G S) : Cap S G (price (score S G)) := ceiling sym loop cy score_le fails

omit [LinearOrder W] in
lemma compare (a : Floor S G (price i)) (b : Cap S G (price j)) (h : i ≤ 5) : i ≤ j := by
  by_contra! q
  obtain ⟨L,l,p⟩ := a
  obtain ⟨D,_,r⟩ := b
  obtain ⟨k,hk,⟨N,m,t⟩,z⟩ := (p.and (r.and (ordered q h (L*D)))).exists
  rw [Nat.cast_mul,mul_assoc] at z
  exact not_le_of_gt z ((hk _ m.1).trans (mul_le_mul_of_nonneg_left t (by positivity)))

omit [LinearOrder W] in
lemma order_floor {f : ℕ → ℝ} (o : Hinge.Order S G f) : Floor S G f := by
  obtain ⟨L,_,p,_,h⟩ := o
  refine ⟨L,p,?_⟩
  filter_upwards [h] with k t N ok
  obtain ⟨m,l,v,_⟩ := t
  exact v.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l.2 ok)) (by positivity))

theorem necessary (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : HasCycle G S) (idx : i ≤ 5) (a : Floor S G (price i)) :
    i ≤ score S G ∧ ∀ j < i, Accept S G j := by
  have h := compare a (envelope sym loop cy) idx
  exact ⟨h,fun _ u => passes (u.trans_le h)⟩

theorem close (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : HasCycle G S) (idx : i ≤ 5) (bad : ¬ Accept S G i) (a : Floor S G (price i)) :
    score S G = i ∧ Hinge.Order S G (price i) := by
  have low := (necessary sym loop cy idx a).1
  obtain ⟨L,l,p⟩ := a
  obtain ⟨U,u,r⟩ := ceiling sym loop cy idx bad
  refine ⟨le_antisymm (Nat.find_min' (finite_test S G) bad) low,L,U,l,u,?_⟩
  filter_upwards [p,r] with k hk h
  obtain ⟨N,m,t⟩ := h
  exact ⟨N,m,hk N m.1,t⟩

end Rainbow.Core88
