import Rainbow.Triangle88
import Rainbow.Orders86

namespace Rainbow.Core88
open Finset Long
open scoped Classical
variable {W V C : Type*} {S : Finset W} {G : W → W → Prop}
  {c : V → V → C} {Y Z : Finset V} {j : C} {q p : V → C} {k : ℕ}

def Branch (S : Finset W) (G : W → W → Prop) (x : W) :=
  ∃ y z, y ≠ z ∧ Toll S G x y ∧ Toll S G x z

def Deep (S : Finset W) (G : W → W → Prop) (x y : W) :=
  Toll S G x y ∧ Branch S G x ∧ Branch S G y

def UniqueDeep (S : Finset W) (G : W → W → Prop) :=
  ∀ x y z w, Deep S G x y → Deep S G z w → (x=z ∧ y=w) ∨ (x=w ∧ y=z)

theorem deep [Fintype V] (loop : ∀ x, ¬ G x x)
    (m : Border c univ Y Z j q p) (cp : Graph.Copy c S G) : UniqueDeep S G := by
  obtain ⟨f,i,e⟩ := cp
  have blade (x y z) (t : Triangle S G x y z) :
      Blade c univ (f x) (f y,f z) := by
    obtain ⟨a,b,d,xy,xz,yz⟩ := t
    have ne {u v} (g : G u v) : u ≠ v := fun q => loop _ (q ▸ g)
    have h := ne xy
    have l := ne xz
    have k := ne yz
    exact ⟨mem_univ _,mem_univ _,fun q => h (i a b q),fun q => l (i a d q),fun q => k (i b d q),
      fun q => (e _ a _ b xy _ a _ d xz q).elim (fun u => k u.2) (fun u => l u.1),
      fun q => (e _ a _ b xy _ b _ d yz q).elim (fun u => h u.1) (fun u => l u.1),
      fun q => (e _ a _ d xz _ b _ d yz q).elim (fun u => h u.1) (fun u => l u.1)⟩
  have hub (x) (hx : Hub S G x) : f x ∈ Y := by
    by_contra out
    have one (y z) (t : Triangle S G x y z) := m.out _ (mem_univ _) out _ _ (blade _ _ _ t)
    apply hx.2
    by_cases ex : ∃ w ∈ S, G x w ∧ c (f x) (f w) = p (f x)
    · obtain ⟨w,hw,g,q⟩ := ex
      have only (y) (hy : y ∈ S) (a : G x y) (u : c (f x) (f y) = p (f x)) : w=y :=
        (e _ hx.1 _ hw g _ hx.1 _ hy a (q.trans u.symm)).elim (fun h => h.2)
          (fun h => h.2.trans h.1)
      exact ⟨w,hw,fun y z t => (one y z t).imp (only y t.2.1 t.2.2.2.1)
        (only z t.2.2.1 t.2.2.2.2.1)⟩
    refine ⟨x,hx.1,?_⟩
    intro y z t
    exact ((one y z t).elim (fun q => ex ⟨y,t.2.1,t.2.2.2.1,q⟩)
      (fun q => ex ⟨z,t.2.2.1,t.2.2.2.2.1,q⟩)).elim
  have hit (x y) (u : Toll S G x y) : G x y ∧ Legal Z j q (f x) (f y) (c (f x) (f y)) := by
    obtain ⟨a,b,z,t⟩ := u
    exact ⟨t.2.2.2.1,m.hub _ (hub _ a) _ (hub _ b) _ (blade _ _ _ t)⟩
  have active (x) (u : Branch S G x) : f x ∈ Z := by
    obtain ⟨y,z,ne,a,b⟩ := u
    by_contra out
    have v := e _ a.1.1 _ a.2.1.1 (hit _ _ a).1 _ b.1.1 _ b.2.1.1 (hit _ _ b).1
      (((hit _ _ a).2.1 out).trans ((hit _ _ b).2.1 out).symm)
    exact ne (v.elim (fun h => h.2) (fun h => h.2.trans h.1))
  have paid (x y) (u : Deep S G x y) : c (f x) (f y) = j :=
    (hit _ _ u.1).2.2.2 (active x u.2.1) (active y u.2.2)
  intro x y z w a b
  exact e _ a.1.1.1 _ a.1.2.1.1 (hit _ _ a.1).1 _ b.1.1.1 _ b.1.2.1.1 (hit _ _ b.1).1
    ((paid _ _ a).trans (paid _ _ b).symm)

theorem deep_bound (loop : ∀ x, ¬ G x x) (bad : ¬ UniqueDeep S G) (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {m | Graph.Universal S G k m} N ∧ (N:ℝ) ≤ 1001*eighth k := by
  have up : Graph.Universal S G k ⌈1000*eighth k⌉₊ := by
    intro n hn e he
    obtain ⟨c,h,Y,Z,j,q,r,m⟩ := marked6 hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) e he
    exact ⟨c,h.1,h.2,fun a => bad (deep loop m a)⟩
  have ex : ∃ n, Graph.Universal S G k n := ⟨_,up⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ eighth k := by
    rw [eighth_eq];exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (seventh_one hk)
  have h : (Nat.find ex : ℝ) ≤ ↑⌈1000*eighth k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex up)
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 1000*eighth k)]

end Rainbow.Core88
