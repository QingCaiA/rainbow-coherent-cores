import Rainbow.Hall88
import Rainbow.Graph

/-! A finite test on the target alone. Labels order the edges for enumeration only. -/
namespace Rainbow.Core88
open Finset
open scoped Classical
universe u
variable {W : Type u} [LinearOrder W] {S T B : Finset W} {G : W → W → Prop}

abbrev Slot (W : Type u) := Option (W ⊕ W)

noncomputable def prim (x : W) : Slot W := some (.inl x)
noncomputable def alt (x : W) : Slot W := some (.inr x)

noncomputable def menu (B : Finset W) (R : W → Prop) (x y : W) : Finset (Slot W) :=
  if x ∈ B then
    if y ∈ B then
      if R x then (if R y then {none} else {alt x,prim y})
      else (if R y then {prim x,alt y} else {prim x,prim y})
    else {prim x}
  else if y ∈ B then {prim y} else {none}

lemma menu_swap (B : Finset W) (R : W → Prop) (x y : W) :
    menu B R x y = menu B R y x := by
  by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> by_cases a : R x <;>
    by_cases b : R y <;> simp [menu,hx,hy,a,b,pair_comm]

lemma available (B : Finset W) (R : W → Prop) (x y : W) : (menu B R x y).Nonempty := by
  unfold menu
  split_ifs <;> simp

noncomputable def front (G : W → W → Prop) (T B : Finset W) :=
  (T ×ˢ T).filter fun p => p.1 ≤ p.2 ∧ G p.1 p.2 ∧ (p.1 ∈ B ∨ p.2 ∈ B)

def Fits (G : W → W → Prop) (T B : Finset W) (R : W → Prop) : Prop :=
  ∀ D : Finset ↥(front G T B), D.card ≤ (D.biUnion fun e => menu B R e.val.1 e.val.2).card

def Move (G : W → W → Prop) (T B : Finset W) : Prop :=
  B ⊆ T ∧ B.Nonempty ∧ ∃ R, Fits G T B R

def Clear (G : W → W → Prop) (S : Finset W) : Prop :=
  ∀ T ⊆ S, T.Nonempty → ∃ B, Move G T B

def Locked (G : W → W → Prop) (T : Finset W) : Prop :=
  T.Nonempty ∧ ¬ ∃ B, Move G T B

noncomputable def core (G : W → W → Prop) (S : Finset W) :=
  S.filter fun x => ∃ T ⊆ S, x ∈ T ∧ Locked G T

lemma hall {R : W → Prop} : Fits G T B R ↔
    ∃ f : ↥(front G T B) → Slot W, Function.Injective f ∧
      ∀ e, f e ∈ menu B R e.val.1 e.val.2 :=
  all_card_le_biUnion_card_iff_existsInjective' _

lemma move_restrict (p : Move G T B) (sub : S ⊆ T) (ne : (S ∩ B).Nonempty) :
    Move G S (S ∩ B) := by
  obtain ⟨_,_,R,h⟩ := p
  obtain ⟨f,i,m⟩ := hall.mp h
  have a : front G S (S ∩ B) ⊆ front G T B := by
    intro e he
    obtain ⟨t,l,g,b⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨product_subset_product sub sub t,l,g,
      b.imp (fun h => (mem_inter.mp h).2) (fun h => (mem_inter.mp h).2)⟩
  let j : ↥(front G S (S ∩ B)) → ↥(front G T B) := fun e => ⟨e.val,a e.property⟩
  refine ⟨inter_subset_left,ne,R,hall.mpr ⟨f ∘ j,fun _ _ q => Subtype.ext
    (congrArg (fun e : ↥(front G T B) => e.val) (i q)),?_⟩⟩
  intro e
  obtain ⟨x,y⟩ := mem_product.mp (mem_filter.mp e.property).1
  simpa only [Function.comp_apply,j,menu,mem_inter,x,y,true_and] using m (j e)

theorem untouched (p : Move G S B) (sub : T ⊆ S) (h : Locked G T) :
    T ⊆ S \ B := by
  intro x hx
  exact mem_sdiff.mpr ⟨sub hx,fun hb => h.2 ⟨_,move_restrict p sub ⟨x,mem_inter.mpr ⟨hx,hb⟩⟩⟩⟩

theorem invariance (p : Move G S B) : core G (S \ B) = core G S := by
  ext x
  constructor
  · intro hx
    obtain ⟨s,T,t,i,l⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp s).1,T,t.trans sdiff_subset,i,l⟩
  intro hx
  obtain ⟨_,T,t,i,l⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨untouched p t l i,T,untouched p t l,i,l⟩

theorem greatest (ne : (core G S).Nonempty) : Locked G (core G S) := by
  refine ⟨ne,?_⟩
  rintro ⟨B,m⟩
  obtain ⟨x,hx⟩ := m.2.1
  obtain ⟨_,T,t,i,l⟩ := mem_filter.mp (m.1 hx)
  have sub : T ⊆ core G S := fun y hy => mem_filter.mpr ⟨t hy,T,t,hy,l⟩
  exact (mem_sdiff.mp (untouched m sub l i)).2 hx

theorem terminal (stuck : ¬ ∃ B, Move G S B) : core G S = S := by
  exact Subset.antisymm (filter_subset ..) fun x hx =>
    mem_filter.mpr ⟨hx,S,Subset.rfl,hx,⟨x,hx⟩,stuck⟩

theorem empty_iff : core G S = ∅ ↔ Clear G S := by
  constructor
  · intro h T t ne
    by_contra bad
    obtain ⟨x,hx⟩ := ne
    exact not_mem_empty x (h ▸ (show x ∈ core G S from
      mem_filter.mpr ⟨t hx,T,t,hx,⟨x,hx⟩,bad⟩))
  intro h
  apply eq_empty_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨_,T,t,_,l⟩ := mem_filter.mp hx
  exact l.2 (h T t l.1)

end Rainbow.Core88

