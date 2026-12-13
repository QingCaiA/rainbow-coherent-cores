import Rainbow.Index88

/-! Situations where the ceiling and a proven forcing certificate meet. -/
namespace Rainbow.Core88
open Finset Filter Canopy Hinge
open scoped Classical
variable {W : Type*} [LinearOrder W] {G : W → W → Prop} {S : Finset W} {a : W}

omit [LinearOrder W] in
lemma linear_floor (loop : ∀ x, ¬ G x x) : Floor S G (price 0) := by
  obtain ⟨D,p,h⟩ := Graph.linear_lower S G loop
  refine ⟨D,p,?_⟩
  filter_upwards [h] with k low N u
  change (k:ℝ) ≤ (D:ℝ)*N
  exact_mod_cast low _ u

omit [LinearOrder W] in
lemma middle_floor (m : Gluing.Middle S G) : Floor S G (price 4) := by
  obtain ⟨D,p,h⟩ := m
  refine ⟨D,p,?_⟩
  filter_upwards [h] with k low N u
  obtain ⟨n,l,v,_⟩ := low
  have a := (div_lt_iff₀ (by exact_mod_cast p : (0:ℝ) < D)).mp v
  change cubeScale k ≤ (D:ℝ)*N
  rw [mul_comm]
  exact a.le.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (l.2 u)) (by positivity))

omit [LinearOrder W] in
lemma p_floor (m : FiveFourths S G) : Floor S G (price 2) := by
  obtain ⟨D,p,h⟩ := m
  refine ⟨D,p,?_⟩
  filter_upwards [h] with k low N u
  obtain ⟨n,l,v,_⟩ := low
  exact v.le.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (l.2 u)) (by positivity))

theorem highest (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (o : Hinge.Order S G scale) : score S G = 5 :=
  le_antisymm score_le (necessary sym loop cy le_rfl (order_floor o)).1

theorem frontier (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (size : 2 ≤ S.card) (fb : Link84.Feedback G S a) :
    (score S G = 2 ↔ (core G S).Nonempty) ∧
    (score S G = 2 → Hinge.Order S G (price 2)) := by
  have iff' : score S G = 2 → (core G S).Nonempty := by
    intro h
    have b := fails (S:=S) (G:=G)
    rw [h] at b
    exact nonempty_iff_ne_empty.mpr b
  have law (b : (core G S).Nonempty) := close sym loop cy (by decide : 2 ≤ 5)
    b.ne_empty (p_floor (exact_order sym loop size fb b))
  exact ⟨⟨iff',fun h => (law h).1⟩,fun h => (law (iff' h)).2⟩

lemma selected (loop : ∀ x, ¬ G x x) (tree : SmallTrees.TwoTree G S) :
    ∃ E, Ports.Inside G S E ∧ E.card + 3 = 2*S.card := by
  induction tree with
  | edge x y ne base =>
    refine ⟨{(x,y)},⟨?_,?_⟩,by rw [card_pair ne,card_singleton]⟩
    · intro i j h k
      simp only [mem_singleton,Prod.mk.injEq] at h k
      exact ne (h.1.symm.trans k.2)
    intro i j h
    simp only [mem_singleton,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨by simp,by simp,(base _ (by simp) _ (by simp)).mpr ne⟩
  | @step S x y z _ hx hy xy fresh _ out _ ih =>
    obtain ⟨E,⟨ori,mem⟩,sz⟩ := ih
    have ne : x ≠ y := fun e => loop _ (e ▸ xy)
    have zx : z ≠ x := fun e => fresh (e.symm ▸ hx)
    have zy : z ≠ y := fun e => fresh (e.symm ▸ hy)
    have o (i) : (z,i) ∉ E := fun h => fresh (mem _ _ h).1
    have r (i) : (i,z) ∉ E := fun h => fresh (mem _ _ h).2.1
    refine ⟨insert (z,x) (insert (z,y) E),⟨?_,?_⟩,?_⟩
    · intro i j h k
      simp only [mem_insert,Prod.mk.injEq] at h k
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|m
      · exact k.elim (fun q => zx q.1.symm) (fun a => a.elim (fun q => zx q.1.symm) (r _))
      · exact k.elim (fun q => zy q.1.symm) (fun a => a.elim (fun q => zy q.1.symm) (r _))
      rcases k with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|t
      · exact r _ m
      · exact r _ m
      exact ori _ _ m t
    · intro i j h
      simp only [mem_insert,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|m
      · exact ⟨mem_insert_self ..,mem_insert_of_mem hx,(out _ hx).mpr (.inl rfl)⟩
      · exact ⟨mem_insert_self ..,mem_insert_of_mem hy,(out _ hy).mpr (.inr rfl)⟩
      obtain ⟨a,b,c⟩ := mem _ _ m
      exact ⟨mem_insert_of_mem a,mem_insert_of_mem b,c⟩
    rw [card_insert_of_not_mem (by simp [ne,o]),card_insert_of_not_mem (o _),
      card_insert_of_not_mem fresh]
    omega

theorem saturated (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (deg : AtMostTwo G S) (size : 5 ≤ S.card) (sat : 4*S.card ≤ Graph.twiceEdges G S + 6) :
    (score S G = 0 ∨ score S G = 2 ∨ score S G = 4) ∧
    Hinge.Order S G (price (score S G)) := by
  have cy := Graph.dense_cycle sym loop (card_pos.mp (by omega : 0 < S.card))
    (by omega : 2*S.card ≤ Graph.twiceEdges G S)
  have done (i : ℕ) (ok : i=0 ∨ i=2 ∨ i=4) (bad : ¬ Accept S G i) (f : Floor S G (price i)) :
      (score S G = 0 ∨ score S G = 2 ∨ score S G = 4) ∧ Hinge.Order S G (price (score S G)) := by
    obtain ⟨e,o⟩ := close sym loop cy (by omega : i ≤ 5) bad f
    rw [e];exact ⟨ok,o⟩
  by_cases a : ∃ v, Apex G S v
  · obtain ⟨v,av⟩ := a
    have p := exact_completion sym loop deg av (by omega) sat
    have tree := ((rooted sym loop).mp p).1
    rcases (decide_apex sym loop tree size av).2.2 with m|q
    · apply done 4 (by decide) _ (middle_floor m)
      intro h
      obtain ⟨E,t,u⟩ := selected loop tree
      have cap := Ports.sparse h _ Subset.rfl ⟨v,av.1⟩ E t
      omega
    exact done 2 (by decide) (((cone_law sym loop size p).1.mpr q).ne_empty) (p_floor q)
  apply done 0 (by decide) _ (linear_floor loop)
  intro h
  obtain ⟨v,hv,incl⟩ := (show DenseOK S G from h) S Subset.rfl (by omega) sat
  exact a ⟨v,hv,fun x hx ne => incl x hx ne.symm⟩

end Rainbow.Core88
