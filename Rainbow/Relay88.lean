import Rainbow.Propagation84
import Rainbow.Glue88

/-! A directed edge can force the primary label at its far end.
The construction may be iterated with no bound on the length. -/
namespace Rainbow.Core88
open Finset Canopy Link84
open scoped Classical
variable {W C : Type*} {S : Finset W} {G : W → W → Prop} {c : W → W → C}
  {a x y z w h u v : W}

def Outside (G : W → W → Prop) (S : Finset W) (a x : W) :=
  x ∈ S ∧ a ≠ x ∧ ¬ G a x

lemma remote (p : Heavy G S a h) : Outside G S a h := ⟨p.1,p.2.1,p.2.2.1⟩

inductive Sends (G : W → W → Prop) (S : Finset W) (a : W) : W → W → Prop
  | start {h z w} (side : Heavy G S a h) (mid : Heavy G S a z)
      (last : Outside G S a w) (e : G z h) (f : G z w) (ne : w ≠ h) : Sends G S a z w
  | more {y z h x u v w} (prev : Sends G S a y z)
      (side : Heavy G S a h) (e : G z h) (d : y ≠ h)
      (arm : Pair G S a z x u v) (uv : u ≠ v) (last : Outside G S a w)
      (f : G z w) (wy : w ≠ y) (wh : w ≠ h) : Sends G S a z w

lemma Sends.ends (p : Sends G S a z w) :
    Outside G S a z ∧ Outside G S a w ∧ G z w := by
  induction p with
  | start _ m l _ f _ => exact ⟨remote m,l,f⟩
  | more _ _ _ _ _ _ l f _ _ ih => exact ⟨ih.2.1,l,f⟩

def Jam (G : W → W → Prop) (S : Finset W) :=
  ∃ a ∈ S, ∃ z w, Sends G S a z w ∧
    (Heavy G S a w ∨ ∃ y, y ≠ z ∧ Sends G S a y w)

structure Scene (G : W → W → Prop) (S : Finset W) (a : W) (c : W → W → C)
    extends Layers c S where
  rainbow : RainbowOn c G S
  sym : ∀ x y, G x y → G y x
  loop : ∀ x, ¬ G x x
  sc : ∀ x y, c x y = c y x
  root : a ∈ S

namespace Scene
variable (l : Scene G S a c)
include l

noncomputable def view (p : Outside G S a z) : View G S a z c :=
  ⟨l.toLayers,l.rainbow,l.sym,l.loop,l.sc,l.root,p.1,p.2.2,p.2.1⟩

lemma receive (s : Outside G S a z) (t : Outside G S a w) (_f : G z w)
    (r : l.right z) (p : c z w ≠ l.primary z) (i : c z w ≠ l.ink z) :
    l.level w ≤ l.level z ∧ (c z w = l.primary w ∨
      (l.right w ∧ c z w = l.mark (l.level z) ∧ c z w = l.mark (l.level w))) := by
  rcases lt_trichotomy (l.level w) (l.level z) with lt|eq|lt
  · exact ⟨lt.le,.inl ((l.sc _ _).trans (l.outer _ t.1 _ s.1 lt))⟩
  · refine ⟨eq.le,?_⟩
    by_cases rw' : l.right w
    · have m := (l.inner _ s.1 _ t.1 eq.symm).1 r rw'
      exact .inr ⟨rw',m,m.trans (congrArg _ eq.symm)⟩
    left
    rw [l.sc] at i ⊢
    exact ((l.inner _ t.1 _ s.1 eq).2.1 rw' r).resolve_right i
  exact (p (l.outer _ s.1 _ t.1 lt)).elim

lemma from_heavy (b : Heavy G S a h) (s : Outside G S a z) (e : G z h) :
    c z h = l.primary z ∨ (l.right z ∧ c z h = l.mark (l.level z)) := by
  obtain ⟨r,_,free⟩ := (l.view (remote b)).full b
  have q := free z s.1 s.2.2 (l.sym _ _ e)
  rw [l.sc]
  exact (l.receive (remote b) s (l.sym _ _ e) r q.1 q.2).2.imp id (fun m => ⟨m.1,m.2.2⟩)

theorem forced (p : Sends G S a z w) :
    c z w = l.primary w ∧ l.level w < l.level a := by
  induction p with
  | @start h z w side mid last e f ne =>
    have s := remote mid
    obtain ⟨r,b,free⟩ := (l.view s).full mid
    have q := free w last.1 last.2.2 f
    have t := l.receive s last f r q.1 q.2
    have d := fork l.rainbow s.1 last.1 side.1 f e ne
    have m : c z h = l.mark (l.level z) := (l.view s).heavy_edge mid side e
    exact ⟨t.2.resolve_right (fun h => d (h.2.1.trans m.symm)),t.1.trans_lt b⟩
  | @more y z h x u v w prev side e d arm uv last f wy wh ih =>
    obtain ⟨t,s,yz⟩ := prev.ends
    have zy := l.sym _ _ yz
    have py : c z y = l.primary z := (l.sc _ _).trans ih.1
    have diff := fork l.rainbow s.1 t.1 side.1 zy e d
    obtain ⟨r,m⟩ := (l.from_heavy side s e).resolve_left (fun q => diff (py.trans q.symm))
    have yx : y ≠ x := fun q => t.2.2 (q.symm ▸ arm.1.2)
    have wx : w ≠ x := fun q => last.2.2 (q.symm ▸ arm.1.2)
    have dx := fork l.rainbow s.1 t.1 arm.1.1 zy arm.2.2.2.1 yx
    have i : c z x = l.ink z :=
      (((l.view s).budget ih.2 arm uv).resolve_left (fun q => dx (py.trans q.symm))).2
    have np : c z w ≠ l.primary z := fun q =>
      fork l.rainbow s.1 last.1 t.1 f zy wy (q.trans py.symm)
    have ni : c z w ≠ l.ink z := fun q =>
      fork l.rainbow s.1 last.1 arm.1.1 f arm.2.2.2.1 wx (q.trans i.symm)
    have b := l.receive s last f r np ni
    exact ⟨b.2.resolve_right (fun q => fork l.rainbow s.1 last.1 side.1 f e wh
      (q.2.1.trans m.symm)),b.1.trans_lt ih.2⟩

lemma clash (p : Sends G S a z w) (b : Heavy G S a w ∨ ∃ y, y ≠ z ∧ Sends G S a y w) :
    False := by
  obtain ⟨s,t,e⟩ := p.ends
  have pw : c w z = l.primary w := (l.sc _ _).trans (l.forced p).1
  rcases b with h|⟨y,ne,other⟩
  · exact ((l.view t).full h).2.2 z s.1 s.2.2 (l.sym _ _ e) |>.1 pw
  exact fork l.rainbow t.1 other.ends.1.1 s.1 (l.sym _ _ other.ends.2.2) (l.sym _ _ e) ne
    (((l.sc _ _).trans (l.forced other).1).trans pw.symm)

end Scene

theorem jam_blocks [LinearOrder W] (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (j : Jam G S) : (core G S).Nonempty := by
  rcases (core G S).eq_empty_or_nonempty with emp|h
  · obtain ⟨C,c,sc,⟨l⟩,r⟩ := (trace_iff sym).mpr emp
    obtain ⟨a,ha,_,_,s,b⟩ := j
    exact False.elim (Scene.clash (⟨l,r,sym,loop,sc,ha⟩ : Scene G S a c) s b)
  exact h

end Rainbow.Core88
