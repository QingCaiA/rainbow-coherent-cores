import Rainbow.Seven88

namespace Rainbow.Core88
open Finset Filter
open scoped Classical
variable {W : Type*} [LinearOrder W] {S : Finset W} {G : W → W → Prop}
  {x y z a : W} {k : ℕ}

omit [LinearOrder W] in
theorem hub_triangle (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (t : Triangle S G x y z) (hx : Hub S G x) (hy : Hub S G y) (hz : Hub S G z)
    (hk : 1 ≤ k) :
    ∃ N : ℕ, IsLeast {n | Graph.Universal S G k n} N ∧ (N:ℝ) ≤ 1001*Long.eighth k := by
  apply deep_bound loop _ hk
  obtain ⟨u,v,w,p,q,r⟩ := t
  have xy : Toll S G x y := ⟨hx,hy,z,u,v,w,p,q,r⟩
  have xz : Toll S G x z := ⟨hx,hz,y,u,w,v,q,p,sym _ _ r⟩
  have yx : Toll S G y x := ⟨hy,hx,z,v,u,w,sym _ _ p,r,q⟩
  have yz : Toll S G y z := ⟨hy,hz,x,v,w,u,r,sym _ _ p,sym _ _ q⟩
  have zx : Toll S G z x := ⟨hz,hx,y,w,u,v,sym _ _ q,sym _ _ r,p⟩
  have zy : Toll S G z y := ⟨hz,hy,x,w,v,u,sym _ _ r,sym _ _ q,sym _ _ p⟩
  have ne {i j} (h : G i j) : i ≠ j := fun e => loop _ (e ▸ h)
  have b : Branch S G x := ⟨_,_,ne r,xy,xz⟩
  intro ok
  exact (ok x y x z ⟨xy,b,_,_,ne q,yx,yz⟩ ⟨xz,b,_,_,ne p,zx,zy⟩).elim
    (fun h => ne r h.2) (fun h => ne q h.1)

theorem seven_saturated (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : Hinge.AtMostTwo G S) (size : 5 ≤ S.card) (sat : 4*S.card ≤ Graph.twiceEdges G S + 6) :
    Hinge.Order S G (value (grade S G)) := by
  have cy := Graph.dense_cycle sym loop (card_pos.mp (by omega : 0 < S.card))
    (by omega : 2*S.card ≤ Graph.twiceEdges G S)
  exact retained sym loop cy (saturated sym loop deg size sat).2

theorem seven_frontier (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (size : 2 ≤ S.card) (fb : Link84.Feedback G S a) :
    (grade S G = 3 ↔ (core G S).Nonempty) ∧
    (grade S G = 3 → Hinge.Order S G (value 3)) := by
  have f : grade S G = 3 → (core G S).Nonempty := by
    intro h
    have e := first_failure (S:=S) (G:=G) |>.2.1
    rw [h] at e
    exact nonempty_iff_ne_empty.mpr e
  have hit (b : (core G S).Nonempty) := seven_exact sym loop cy (by decide : 3 ≤ 6)
    b.ne_empty (p_floor (exact_order sym loop size fb b))
  exact ⟨⟨f,fun b => (hit b).1⟩,fun h => (hit (f h)).2⟩

namespace Ladder

theorem cycle (n : ℕ) : Graph.HasCycle edge (sites n) := by
  let f (i : ℕ) := if i = 1 then 2 else if i = 2 then 3 else 0
  have a := arm (n:=n) (i:=0) (by omega) (d:=1) (.inl rfl)
  refine ⟨3,f,by decide,rfl,?_,?_⟩
  · intro i hi j hj e
    simp only [mem_coe,mem_range] at hi hj
    unfold f at e
    split_ifs at e <;> omega
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with rfl|rfl|rfl
  · exact ⟨apex n,a.1.2⟩
  · exact ⟨a.1.1,a.2.2.2.2.1⟩
  exact ⟨a.2.1.1,sym _ _ a.2.1.2⟩

theorem graded {n : ℕ} (h : 2 ≤ n) :
    ¬ Link84.Reject edge (sites n) ∧ score (sites n) edge = 2 ∧ grade (sites n) edge = 3 ∧
      Hinge.Order (sites n) edge (fun k => (k:ℝ)^((5:ℝ)/4)) := by
  obtain ⟨l,fb,m,_,b,_⟩ := family h
  have size : 2 ≤ (sites n).card := by omega
  have old := frontier sym loop (cycle n) size fb
  have new := seven_frontier sym loop (cycle n) size fb
  exact ⟨m,old.1.mpr b,new.1.mpr b,new.2 (new.1.mpr b)⟩

end Ladder
end Rainbow.Core88
