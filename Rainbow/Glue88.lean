import Rainbow.Trace88
namespace Rainbow.Core88
open Finset Canopy
open scoped Classical
universe u
variable {W : Type u} [LinearOrder W] {G : W → W → Prop} {S B : Finset W}

theorem prepend (sym : ∀ x y, G x y → G y x) (p : Move G S B)
    (t : Trace G (S \ B)) : Trace G S := by
  obtain ⟨R,d,sd,dm,rd⟩ := assignment p sym
  obtain ⟨C,c,sc,⟨l⟩,rc⟩ := t
  let L (x : W) := if x ∈ B then 0 else l.level x + 1
  let P (x : W) : Slot W ⊕ C := if x ∈ B then .inl (prim x) else .inr (l.primary x)
  let I (x : W) : Slot W ⊕ C := if x ∈ B then .inl (alt x) else .inr (l.ink x)
  let A (x : W) := if x ∈ B then R x else l.right x
  let M (n : ℕ) : Slot W ⊕ C := if n = 0 then .inl none else .inr (l.mark (n-1))
  let F (x y : W) : Slot W ⊕ C :=
    if x ∈ B ∨ y ∈ B then .inl (d x y) else .inr (c x y)
  refine ⟨_,F,fun x y => ?_,⟨L,P,M,A,I,?_,?_⟩,?_⟩
  · simp only [F,or_comm,sd x y,sc x y]
  · intro x hx y hy lt
    by_cases b : x ∈ B
    · have v : y ∉ B := by intro q;simp [L,q] at lt
      have e : d x y = prim x := by simpa [menu,b,v] using dm x y
      simp [P,F,b,e]
    have v : y ∉ B := by intro q;simp [L,q] at lt
    have e := l.outer _ (mem_sdiff.mpr ⟨hx,b⟩) _ (mem_sdiff.mpr ⟨hy,v⟩)
      (by simpa [L,b,v] using lt)
    simp [P,F,b,v,e]
  · intro x hx y hy eq
    by_cases b : x ∈ B
    · have v : y ∈ B := by by_contra q;simp [L,b,q] at eq
      have e := dm x y
      by_cases a : R x <;> by_cases z : R y <;>
        simp [L,M,A,F,P,I,menu,b,v,a,z] at e ⊢ <;> exact e
    have v : y ∉ B := by intro q;simp [L,b,q] at eq
    have e := l.inner _ (mem_sdiff.mpr ⟨hx,b⟩) _ (mem_sdiff.mpr ⟨hy,v⟩)
      (by simpa [L,b,v] using eq)
    simpa [L,M,A,F,P,I,b,v] using e
  intro x hx y hy xy z hz w hw zw eq
  unfold F at eq
  split at eq <;> split at eq
  · exact rd _ hx _ hy ⟨xy,by assumption⟩ _ hz _ hw ⟨zw,by assumption⟩ (Sum.inl.inj eq)
  · contradiction
  · contradiction
  rename_i a b
  exact rc _ (mem_sdiff.mpr ⟨hx,fun e => a (.inl e)⟩)
    _ (mem_sdiff.mpr ⟨hy,fun e => a (.inr e)⟩) xy
    _ (mem_sdiff.mpr ⟨hz,fun e => b (.inl e)⟩)
    _ (mem_sdiff.mpr ⟨hw,fun e => b (.inr e)⟩) zw (Sum.inr.inj eq)

theorem trace_iff (sym : ∀ x y, G x y → G y x) : Trace G S ↔ core G S = ∅ := by
  constructor
  · rintro ⟨_,_,sc,p,r⟩
    exact empty_iff.mpr (clear_of_layers sc p r)
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro h
    rcases S.eq_empty_or_nonempty with s|ne
    · subst S
      exact ⟨Slot W,fun _ _ => none,fun _ _ => rfl,
        ⟨fun _ => 0,fun _ => none,fun _ => none,fun _ => False,fun _ => none,
          by simp,by simp⟩,by simp [RainbowOn]⟩
    obtain ⟨B,b⟩ := empty_iff.mp h _ Subset.rfl ne
    obtain ⟨x,hx⟩ := b.2.1
    have lt : S \ B ⊂ S := ⟨sdiff_subset,fun m => (mem_sdiff.mp (m (b.1 hx))).2 hx⟩
    exact prepend sym b (ih _ lt ((invariance b).trans h))

theorem step_iff (sym : ∀ x y, G x y → G y x) (p : Move G S B) :
    Trace G S ↔ Trace G (S \ B) := by rw [trace_iff sym,trace_iff sym,invariance p]

end Rainbow.Core88
