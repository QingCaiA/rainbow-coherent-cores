import Rainbow.Ladder88

/-! The three local obstructions of the earlier test all miss this family. -/
namespace Rainbow.Core88.Ladder
open Finset Link84
open scoped Classical
variable {n a z x u v y b d w t : ℕ}

lemma tri (e : edge a x) (f : edge a y) (g : edge x y) :
    a=0 ∨ x=0 ∨ y=0 := by
  unfold edge up at *
  omega

lemma root (p : Pair edge (sites n) a z x u v) (q : Pair edge (sites n) a z y b d)
    (ne : x ≠ y ∧ x ≠ b ∧ u ≠ y ∧ u ≠ b) : a = 0 := by
  have m := tri p.1.2 p.2.1.2 p.2.2.2.2.1
  have l := tri q.1.2 q.2.1.2 q.2.2.2.2.1
  omega

lemma visible (s : Spoke edge (sites n) 0 x) : 0 < x ∧ digit x ≠ 0 := by
  have h := s.2
  unfold edge up at h
  omega

lemma hidden (s : Outside edge (sites n) 0 x) : 0 < x ∧ digit x = 0 := by
  obtain ⟨_,a,e⟩ := s
  unfold edge up at e
  omega

lemma digit_node (i d) (bd : d ≤ 6) : digit (node i d) = d := by
  unfold digit node
  omega

lemma center (i l : ℕ) (p : 0 < i ∧ digit i ≠ 0) (m : 0 < l ∧ digit l ≠ 0)
    (h : up i l) : parent l = i ∧ (digit i = 1 ∨ digit i = 4) ∧
      digit l ≠ 1 ∧ digit l ≠ 4 := by
  have k := (h.2.resolve_left (by omega)).2
  refine ⟨k,?_⟩
  have a := p.2
  rw [← k] at a ⊢
  by_cases w : digit l = 1 ∨ digit l = 4
  · rw [parent,if_neg m.2,if_pos w,digit_node _ 0 (by decide)] at a
    contradiction
  refine ⟨?_,fun e => w (.inl e),fun e => w (.inr e)⟩
  rw [parent,if_neg m.2,if_neg w]
  split
  · exact .inl (digit_node _ 1 (by decide))
  exact .inr (digit_node _ 4 (by decide))

lemma position (s : Outside edge (sites n) 0 z) (v : Spoke edge (sites n) 0 x)
    (e : edge z x) : (x=z+1 ∨ x=z+4) ∧ (x=z+4 → full n (ix z)) := by
  obtain ⟨zp,m⟩ := hidden s
  obtain ⟨xp,r⟩ := visible v
  have l := (mem_filter.mp v.1).2
  rcases e with e|e
  · have k := (e.2.resolve_left (by omega)).2
    unfold parent at k
    split_ifs at k <;> simp only [node,ix,digit,full] at * <;> omega
  have k := (e.2.resolve_left (by omega)).2
  rw [← k,parent,if_pos m,digit_node _ 0 (by decide)] at r
  exact (r rfl).elim

lemma terminal_leaf {z' : ℕ} (s : Spoke edge (sites n) 0 x) (v : Spoke edge (sites n) 0 u)
    (q : Spoke edge (sites n) 0 t) (e : edge x u) (f : edge u t)
    (z : Outside edge (sites n) 0 z') (r : edge z' x) : x=t := by
  have k := (position z s r).1
  have j := hidden z
  have a := visible s
  have b := visible v
  have c := visible q
  rcases e with e|e <;> rcases f with f|f
  · have b₀ := center x u a b e
    have := center u t b c f
    omega
  · exact (center x u a b e).1.symm.trans (center t u c b f).1
  · have h := center u x b a e
    simp only [digit] at h j;omega
  have h := center u x b a e
  simp only [digit] at h j;omega

lemma heavy_index (p : Heavy edge (sites n) a z) : a = 0 ∧ 0 < z ∧ digit z = 0 ∧
    full n (ix z) := by
  have s := remote p
  obtain ⟨_,_,_,x,u,v,y,i,j,l,m,r⟩ := p
  simp at l
  have e := root m r (by omega)
  subst a
  have f := position s m.1 m.2.2.2.1
  have g := position s r.1 r.2.2.2.1
  exact ⟨rfl,(hidden s).1,(hidden s).2,by
    by_cases t : x=z+4
    · exact f.2 t
    exact g.2 (by omega)⟩

lemma old_match (hn : 2 ≤ n) (p : Heavy edge (sites n) a z)
    (q : Heavy edge (sites n) a x) (e : edge z x) :
    (ix z = ix x+1 ∧ ix z%2=1) ∨ (ix x=ix z+1 ∧ ix x%2=1) := by
  obtain ⟨_,p1,p2,p3⟩ := heavy_index p
  obtain ⟨_,q1,q2,q3⟩ := heavy_index q
  unfold edge up parent at e
  rw [if_pos p2,if_pos q2] at e
  simp only [node,full,digit,ix] at *
  omega

theorem no_conflict (hn : 2 ≤ n) (a) : ¬ Conflict edge (sites n) a := by
  rintro ⟨z,x,y,p,q,r,ne,e,f⟩
  have u := old_match hn p q e
  have v := old_match hn p r f
  have k := heavy_index q
  have j := heavy_index r
  simp only [digit,ix] at u v k j
  omega

theorem no_test (s : Outside edge (sites n) a z) : ¬ Test edge (sites n) a z := by
  rintro (⟨x,u,v,y,i,j,w,b,d,l,m,r,o⟩|⟨x,u,v,p,q,y,i,j,w,t,l,m,r⟩)
  · simp at l
    have h := root m r ⟨l.1.2.2.1,l.1.2.2.2.1,l.2.1.2.1,l.2.1.2.2.1⟩
    have xy := l.1.2.2.1
    have xw := l.1.2.2.2.2.2.1
    have yw := l.2.2.2.1.2.2.1
    clear l
    subst a
    have x₁ := (position s m.1 m.2.2.2.1).1
    have y₁ := (position s r.1 r.2.2.2.1).1
    have w₁ := (position s o.1 o.2.2.2.1).1
    omega
  simp at l
  have h := root m.1 r.1 ⟨l.1.2.2.2.2.1,l.1.2.2.2.2.2.1,l.2.1.2.2.2.1,l.2.1.2.2.2.2.1⟩
  subst a
  have e := terminal_leaf m.1.1 m.1.2.1 m.2.1 m.1.2.2.2.2.1 m.2.2.2.1 s m.1.2.2.2.1
  exact l.1.2.2.1 e

end Rainbow.Core88.Ladder
