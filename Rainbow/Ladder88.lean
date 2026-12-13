import Rainbow.Relay88

/-! A path of relays. Each position has a pendant connector. The root is 0.
The path connectors have even indices, the pendant connectors odd indices. -/
namespace Rainbow.Core88.Ladder
open Finset Link84
open scoped Classical

noncomputable def node (i d : ℕ) := 7*i+d+1
noncomputable def ix (x : ℕ) := (x-1)/7
noncomputable def digit (x : ℕ) := (x-1)%7
def full (n i : ℕ) := i%2 = 1 ∨ i = 0 ∨ i = 2*n

noncomputable def sites (n : ℕ) := (range (14*(n+1)+1)).filter fun x =>
  digit x ≤ 3 ∨ full n (ix x)

noncomputable def parent (x : ℕ) :=
  if digit x = 0 then node (ix x + (ix x)%2 - 2) 0
  else if digit x = 1 ∨ digit x = 4 then node (ix x) 0
  else if digit x < 4 then node (ix x) 1 else node (ix x) 4

def up (x y : ℕ) := x < y ∧
  ((x=0 ∧ digit y ≠ 0) ∨ (0 < x ∧ parent y = x))

def edge (x y : ℕ) := up x y ∨ up y x

lemma sym (x y) : edge x y → edge y x := Or.symm
lemma loop (x) : ¬ edge x x := by simp [edge,up]

variable {n i x y z : ℕ}
lemma apex (n) : 0 ∈ sites n := by simp [sites,digit]

lemma mem (h : i ≤ 2*n+1) {d : ℕ} (small : d ≤ 6) (ok : d ≤ 3 ∨ full n i) :
    node i d ∈ sites n := by
  simp only [sites,mem_filter,mem_range,node,digit,ix,full] at *
  omega

lemma out (h : i ≤ 2*n+1) : Outside edge (sites n) 0 (node i 0) := by
  refine ⟨mem h (by decide) (.inl (by decide)),?_,?_⟩
  · unfold node;omega
  simp only [edge,up,node,digit]
  omega

lemma side_edge (i) : edge (node (2*i) 0) (node (2*i+1) 0) := by
  left
  all_goals simp only [up,parent,digit,ix,node]
  all_goals split_ifs <;> omega

lemma path_edge (i) : edge (node (2*i) 0) (node (2*(i+1)) 0) := by
  left
  simp only [up,parent,digit,ix,node]
  split_ifs <;> omega

lemma arm {d : ℕ} (h : i ≤ 2*n+1) (a : d = 1 ∨ d = 4 ∧ full n i) :
    Pair edge (sites n) 0 (node i 0) (node i d) (node i (d+1)) (node i (d+2)) := by
  have sp (e) (p : d ≤ e) (q : e ≤ d+2) : Spoke edge (sites n) 0 (node i e) := by
    refine ⟨mem h (by omega) (by rcases a with rfl|⟨rfl,f⟩;exact .inl (by omega);exact .inr f),?_⟩
    left
    refine ⟨by unfold node;omega,Or.inl ⟨rfl,?_⟩⟩
    simp only [digit,node]
    omega
  refine ⟨sp _ le_rfl (by omega),sp _ (by omega) (by omega),sp _ (by omega) le_rfl,
    Or.inl ?_,Or.inl ?_,Or.inl ?_⟩
  all_goals simp only [up,parent,digit,ix,node]
  all_goals split_ifs <;> omega

lemma heavy (h : i ≤ 2*n+1) (f : full n i) : Heavy edge (sites n) 0 (node i 0) := by
  have p := out h
  refine ⟨p.1,p.2.1,p.2.2,_,_,_,_,_,_,?_,arm (d:=1) h (.inl rfl),arm (d:=4) h (.inr ⟨rfl,f⟩)⟩
  simp [node]

lemma leaf (h : i ≤ n) : Heavy edge (sites n) 0 (node (2*i+1) 0) := by
  apply heavy (by omega)
  unfold full;omega

theorem chain (h : i < n) :
    Sends edge (sites n) 0 (node (2*i) 0) (node (2*(i+1)) 0) := by
  induction i with
  | zero =>
    exact .start (leaf (Nat.zero_le _)) (heavy (by omega) (.inr (.inl rfl)))
      (out (by omega)) (side_edge 0) (path_edge 0) (by decide)
  | succ i ih =>
    exact .more (ih (by omega)) (leaf (Nat.le_of_lt h)) (side_edge (i+1)) (by unfold node;omega)
      (arm (d:=1) (by omega) (.inl rfl)) (by unfold node;omega) (out (by omega))
      (path_edge (i+1)) (by unfold node;omega) (by unfold node;omega)

theorem blocked (h : 1 ≤ n) : Jam edge (sites n) := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  exact ⟨0,apex _,_,_,chain (Nat.lt_succ_self i),
    Or.inl (heavy (by omega) (.inr (.inr rfl)))⟩

theorem forest (n : ℕ) :
    ∀ T ⊆ sites n, 0 ∉ T → T.Nonempty → ∃ x ∈ T,
      ∀ i ∈ T, ∀ j ∈ T, edge x i → edge x j → i=j := by
  intro T _ no ne
  refine ⟨T.max' ne,max'_mem T ne,?_⟩
  have only (x) (hx : x ∈ T) (e : edge (T.max' ne) x) : parent (T.max' ne) = x := by
    have a := le_max' T x hx
    have b : x ≠ 0 := fun t => no (t ▸ hx)
    rcases e with f|f
    · exact (not_lt_of_ge a f.1).elim
    exact (f.2.resolve_left (fun h => b h.1)).2
  exact fun i hi j hj a b => (only i hi a).symm.trans (only j hj b)

end Rainbow.Core88.Ladder

