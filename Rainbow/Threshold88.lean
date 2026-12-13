import Rainbow.Glue88
import Rainbow.Forest84

namespace Rainbow.Core88
open Finset Canopy Filter
open scoped Classical
universe u
variable {W : Type u} [LinearOrder W] {G : W → W → Prop} {S : Finset W} {a : W} {k n : ℕ}

/- A trace can always be read on a complete finite host, including all its nonedges. -/
omit [LinearOrder W] in
theorem finite_host (p : Trace G S) (ha : a ∈ S) :
    ∃ (C : Type u) (c : ↥S → ↥S → C), (∀ x y, c x y = c y x) ∧
      Layered c univ ∧ Graph.Copy c S G := by
  obtain ⟨C,c,sc,l,r⟩ := p
  let f (x : W) : ↥S := if h : x ∈ S then ⟨x,h⟩ else ⟨a,ha⟩
  have eq (x) (hx : x ∈ S) : (f x).val = x := by simp [f,hx]
  refine ⟨C,fun x y => c x.val y.val,fun _ _ => sc _ _,
    map_layers l Subtype.val (fun x _ => x.property) (Subtype.val_injective.injOn) (by intros;rfl),
    f,?_,?_⟩
  · intro x hx y hy e
    exact (eq _ hx).symm.trans ((congrArg Subtype.val e).trans (eq _ hy))
  intro x hx y hy e z hz w hw g t
  simp only [eq _ hx,eq _ hy,eq _ hz,eq _ hw] at t
  exact r _ hx _ hy e _ hz _ hw g t

theorem extends_old (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (old : Link84.Reject G S) : (core G S).Nonempty := by
  rcases (core G S).eq_empty_or_nonempty with z|p
  · have save := old
    obtain ⟨_,hx,_⟩ := save
    obtain ⟨_,_,sc,l,h⟩ := finite_host ((trace_iff sym).mpr z) hx
    exact (Link84.exclude sc l sym loop old h).elim
  exact p

theorem simultaneous (hk : 65536 ≤ k) (hn : multiplier * rate k ≤ n)
    (w : Fin k → ℕ) (hw : (∑ i,w i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches w c ∧
      ∀ (A : Type*) [LinearOrder A] (X : Finset A) (H : A → A → Prop),
        Graph.Copy c X H → core H X = ∅ := by
  obtain ⟨c,sc,m,p⟩ := construct hk hn w hw
  refine ⟨c,⟨sc,m⟩,?_⟩
  intro A _ X H cp
  obtain ⟨_,sd,l,h⟩ := trace_of_copy sc p cp
  exact empty_iff.mpr (clear_of_layers sd l h)

theorem upper (bad : (core G S).Nonempty) (hk : 65536 ≤ k) :
    Graph.Universal S G k ⌈multiplier * rate k⌉₊ := by
  intro n hn w hw
  obtain ⟨c,m,ok⟩ := simultaneous (n := n) hk ((Nat.le_ceil _).trans (Nat.cast_le.mpr hn)) w hw
  exact ⟨c,m.1,m.2,fun h => bad.ne_empty (ok W S G h)⟩

theorem rounded (bad : (core G S).Nonempty) (hk : 65536 ≤ k) :
    ∃ N : ℕ, IsLeast {m | Graph.Universal S G k m} N ∧ (N:ℝ) ≤ (multiplier+1:ℕ)*rate k := by
  have u := upper bad hk
  have ex : ∃ N, Graph.Universal S G k N := ⟨_,u⟩
  refine ⟨Nat.find ex,Nat.isLeast_find ex,?_⟩
  have one : 1 ≤ rate k :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ k)) (by norm_num)
  have h : (Nat.find ex:ℝ) ≤ ↑⌈multiplier*rate k⌉₊ := Nat.cast_le.mpr (Nat.find_min' ex u)
  have ht := Nat.ceil_lt_add_one (by positivity : 0 ≤ multiplier*rate k)
  push_cast
  linarith only [h,ht,one]

theorem exact_order (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (size : 2 ≤ S.card) (fb : Link84.Feedback G S a) (bad : (core G S).Nonempty) :
    FiveFourths S G := by
  obtain ⟨H,hs,hl,p,i⟩ := Link84.cover_of_feedback sym loop size fb
  obtain ⟨tree,ap⟩ := (rooted hs hl).mp p
  obtain ⟨L,pos,low⟩ := lower hs hl tree ap
  refine ⟨L,pos,?_⟩
  filter_upwards [low,eventually_ge_atTop 65536] with k lo hk
  obtain ⟨N,m,u⟩ := rounded bad hk
  exact ⟨N,m,lo _ (Link84.mono id (fun _ _ _ _ e => e) (fun _ h => h) i m.1),u⟩

theorem cone_law (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (size : 5 ≤ S.card) (p : Grown G a S) :
    ((core G S).Nonempty ↔ FiveFourths S G) ∧
    (core G S = ∅ ↔ Gluing.Middle S G) := by
  obtain ⟨tree,ap⟩ := (rooted sym loop).mp p
  obtain ⟨_,branch,cases⟩ := Hinge.decide_apex sym loop tree size ap
  have forward := exact_order sym loop (by omega : 2 ≤ S.card)
    (Link84.feedback_of_cover sym loop p (fun _ _ _ _ e => e))
  have no (h : FiveFourths S G) (z : core G S = ∅) : False := by
    obtain ⟨_,_,sc,l,q⟩ := finite_host ((trace_iff sym).mpr z) ap.1
    exact obstruction_free sc l sym loop p (branch.mp h) q
  exact ⟨⟨forward,fun h => nonempty_iff_ne_empty.mpr (no h)⟩,
    ⟨fun z => cases.resolve_right (fun h => no h z),fun m => by
      by_contra e;exact Hinge.separate (forward (nonempty_iff_ne_empty.mpr e)) m⟩⟩

end Rainbow.Core88
