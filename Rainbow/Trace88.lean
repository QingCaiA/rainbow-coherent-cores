import Rainbow.Offers88
import Rainbow.Layers
import Rainbow.Paths

namespace Rainbow.Core88
open Finset Canopy
open scoped Classical
universe u
variable {W : Type u} [LinearOrder W] {C : Type*}
  {G : W → W → Prop} {S T B : Finset W} {c : W → W → C}

def Trace (G : W → W → Prop) (S : Finset W) : Prop :=
  ∃ (C : Type u) (c : W → W → C), (∀ x y, c x y = c y x) ∧ Layered c S ∧ RainbowOn c G S

omit [LinearOrder W] in
lemma trace_of_copy {V : Type*} [Fintype V] {c : V → V → C} (sc : ∀ x y, c x y = c y x)
    (p : Layered c univ) (cp : Graph.Copy c S G) :
    ∃ d : W → W → C, (∀ x y, d x y = d y x) ∧ Layered d S ∧ RainbowOn d G S := by
  obtain ⟨f,i,e⟩ := cp
  exact ⟨fun x y => c (f x) (f y),fun _ _ => sc _ _,
    map_layers p f (fun _ _ => mem_univ _) i (fun _ _ _ _ => rfl),e⟩

theorem clear_of_layers (sc : ∀ x y, c x y = c y x) (p : Layered c S)
    (h : RainbowOn c G S) : Clear G S := by
  obtain ⟨l⟩ := p
  intro T sub ne
  obtain ⟨v,hv,lo⟩ := exists_min_image T l.level ne
  let B := T.filter (fun x => l.level x = l.level v)
  let read : Slot W → C := fun s => s.elim (l.mark (l.level v)) (Sum.elim l.primary l.ink)
  have eq (x) (hx : x ∈ B) : l.level x = l.level v := (mem_filter.mp hx).2
  have lt (x) (hx : x ∈ T) (o : x ∉ B) : l.level v < l.level x :=
    (lo x hx).lt_of_ne fun t => o (mem_filter.mpr ⟨hx,t.symm⟩)
  have one (x) (hx : x ∈ T) (y) (hy : y ∈ T) (b : x ∈ B) :
      ∃ u ∈ menu B l.right x y, read u = c x y := by
    by_cases d : y ∈ B
    · have f := l.inner x (sub hx) y (sub hy) ((eq _ b).trans (eq _ d).symm)
      have g := l.inner y (sub hy) x (sub hx) ((eq _ d).trans (eq _ b).symm)
      by_cases r : l.right x
      · by_cases s : l.right y
        · exact ⟨none,by simp [menu,b,d,r,s],by simpa only [eq _ b] using (f.1 r s).symm⟩
        rcases g.2.1 s r with q|q
        · exact ⟨prim y,by simp [menu,b,d,r,s],(sc x y |>.trans q).symm⟩
        exact ⟨alt x,by simp [menu,b,d,r,s],(sc x y |>.trans q).symm⟩
      by_cases s : l.right y
      · rcases f.2.1 r s with q|q
        · exact ⟨prim x,by simp [menu,b,d,r,s],q.symm⟩
        exact ⟨alt y,by simp [menu,b,d,r,s],q.symm⟩
      rcases f.2.2 r s with q|q
      · exact ⟨prim x,by simp [menu,b,d,r,s],q.symm⟩
      exact ⟨prim y,by simp [menu,b,d,r,s],q.symm⟩
    exact ⟨prim x,by simp [menu,b,d],(l.outer _ (sub hx) _ (sub hy)
      ((eq _ b).trans_lt (lt _ hy d))).symm⟩
  have claim (e : ↥(front G T B)) :
      ∃ u ∈ menu B l.right e.val.1 e.val.2, read u = c e.val.1 e.val.2 := by
    obtain ⟨m,_,_,a|a⟩ := mem_filter.mp e.property
    · exact one _ (mem_product.mp m).1 _ (mem_product.mp m).2 a
    rw [menu_swap,sc]
    exact one _ (mem_product.mp m).2 _ (mem_product.mp m).1 a
  choose f fm fe using claim
  refine ⟨B,filter_subset ..,⟨v,mem_filter.mpr ⟨hv,rfl⟩⟩,l.right,hall.mpr ⟨f,?_,fm⟩⟩
  intro x y t
  obtain ⟨a,b,d,_⟩ := mem_filter.mp x.property
  obtain ⟨j,k,g,_⟩ := mem_filter.mp y.property
  apply Subtype.ext
  rcases h _ (sub (mem_product.mp a).1) _ (sub (mem_product.mp a).2) d
    _ (sub (mem_product.mp j).1) _ (sub (mem_product.mp j).2) g
    ((fe x).symm.trans ((congrArg read t).trans (fe y))) with q|⟨q,r⟩
  · exact Prod.ext q.1 q.2
  have u : x.val.1 = x.val.2 := le_antisymm b (by rw [q,r];exact k)
  exact Prod.ext (u.trans r) (u.symm.trans q)

lemma assignment (p : Move G S B) (sym : ∀ x y, G x y → G y x) :
    ∃ (R : W → Prop) (d : W → W → Slot W), (∀ x y, d x y = d y x) ∧
      (∀ x y, d x y ∈ menu B R x y) ∧
      RainbowOn d (fun x y => G x y ∧ (x ∈ B ∨ y ∈ B)) S := by
  obtain ⟨_,_,R,h⟩ := p
  obtain ⟨f,i,m⟩ := hall.mp h
  let pick (e : W × W) := if a : e ∈ front G S B then f ⟨e,a⟩
    else (available B R e.1 e.2).choose
  have ok (e : W × W) : pick e ∈ menu B R e.1 e.2 := by
    unfold pick
    split
    · exact m _
    exact (available ..).choose_spec
  let pair (x y : W) := (min x y,max x y)
  have loc (x) (hx : x ∈ S) (y) (hy : y ∈ S) (a : G x y ∧ (x ∈ B ∨ y ∈ B)) :
      pair x y ∈ front G S B := by
    rcases le_total x y with l|l
    · rw [show pair x y = (x,y) from Prod.ext (min_eq_left l) (max_eq_right l)]
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,l,a⟩
    rw [show pair x y = (y,x) from Prod.ext (min_eq_right l) (max_eq_left l)]
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hy,hx⟩,l,sym _ _ a.1,a.2.symm⟩
  refine ⟨R,fun x y => pick (pair x y),fun x y => by simp [pair,min_comm,max_comm],?_,?_⟩
  · intro x y
    rcases le_total x y with l|l
    · simpa only [pair,min_eq_left l,max_eq_right l] using ok (x,y)
    rw [menu_swap]
    simpa only [pair,min_eq_right l,max_eq_left l] using ok (y,x)
  intro x hx y hy a z hz w hw b e
  change pick (pair x y) = pick (pair z w) at e
  unfold pick at e
  rw [dif_pos (loc _ hx _ hy a),dif_pos (loc _ hz _ hw b)] at e
  have q : pair x y = pair z w := congrArg (fun u : ↥(front G S B) => u.val) (i e)
  rcases le_total x y with l|l <;> rcases le_total z w with t|t
  · left;simpa [pair,min_eq_left l,max_eq_right l,min_eq_left t,max_eq_right t] using q
  · right;simpa [pair,min_eq_left l,max_eq_right l,min_eq_right t,max_eq_left t] using q
  · right;simpa [pair,min_eq_right l,max_eq_left l,min_eq_left t,max_eq_right t,and_comm] using q
  left;simpa [pair,min_eq_right l,max_eq_left l,min_eq_right t,max_eq_left t,and_comm] using q

end Rainbow.Core88
