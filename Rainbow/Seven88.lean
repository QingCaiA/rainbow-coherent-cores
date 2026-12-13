import Rainbow.Double88
import Rainbow.Frontier88

namespace Rainbow.Core88
open Filter Long Nested
open scoped Classical
variable {W : Type*} [LinearOrder W] {S : Finset W} {G : W → W → Prop} {i j : ℕ}

noncomputable def value (i : ℕ) : ℕ → ℝ :=
  Nat.casesOn (motive := fun _ => ℕ → ℝ) i (Nat.cast) (fun r0 =>
    Nat.casesOn (motive := fun _ => ℕ → ℝ) r0 (eighth) (fun r1 =>
      price (r1+1)))

noncomputable def test (S : Finset W) (G : W → W → Prop) (i : ℕ) : Prop :=
  Nat.casesOn (motive := fun _ => Prop) i (DenseOK S G) (fun r0 =>
    Nat.casesOn (motive := fun _ => Prop) r0 (UniqueDeep S G) (fun r1 =>
      Accept S G (r1+1)))

noncomputable def grade (S : Finset W) (G : W → W → Prop) :=
  if score S G = 0 then 0 else if UniqueDeep S G then score S G + 1 else 1

lemma new_low : Gap Nat.cast eighth := by
  intro M
  filter_upwards [eventually_gt_atTop (M^7)] with k h
  have pos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have e : (M:ℝ) < seventh k := by
    by_contra! no
    have u := pow_le_pow_left₀ (show 0 ≤ seventh k by unfold seventh;positivity) no 7
    rw [seventh_pow] at u
    exact (not_le_of_lt h) (by exact_mod_cast u)
  rw [eighth_eq,mul_comm]
  exact mul_lt_mul_of_pos_left e pos

lemma new_high : Gap eighth sixth := by
  intro M
  filter_upwards [eventually_gt_atTop (M^35)] with k h
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have z : (M:ℝ)^35 < (k:ℝ)^2 := by
    exact_mod_cast lt_of_lt_of_le h (show k ≤ k^2 by nlinarith)
  by_contra! no
  have u := pow_le_pow_left₀ (show 0 ≤ sixth k by unfold sixth;positivity) no 35
  have q : eighth k ^ 35 = (k:ℝ)^40 := by
    unfold eighth
    rw [← Real.rpow_mul_natCast kp.le,show (8:ℝ)/7*↑(35:ℕ) = ↑(40:ℕ) by norm_num,
      Real.rpow_natCast]
  have v : sixth k ^ 35 = (k:ℝ)^42 := by
    unfold sixth
    rw [← Real.rpow_mul_natCast kp.le,show (6:ℝ)/5*↑(35:ℕ) = ↑(42:ℕ) by norm_num,
      Real.rpow_natCast]
  rw [v,mul_pow,q] at u
  have a := mul_lt_mul_of_pos_right z (by positivity : 0 < (k:ℝ)^40)
  rw [← pow_add] at a
  exact not_lt_of_ge u a

theorem strict (ij : i < j) (bound : j ≤ 6) : Gap (value i) (value j) := by
  have step (v : ℕ) (h : v < 6) : Gap (value v) (value (v+1)) := by
    rcases v with _|_|v
    · exact new_low
    · exact new_high
    exact ordered (show v+1 < v+2 by omega) (by omega)
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ij) with h|rfl
    · intro M
      filter_upwards [ih h (by omega) M,step j (by omega) 1] with k a b
      exact a.trans (by simpa using b)
    exact step _ (by omega)

theorem first_failure :
    grade S G ≤ 6 ∧ ¬ test S G (grade S G) ∧ ∀ i < grade S G, test S G i := by
  have u := score_le (S:=S) (G:=G)
  have b := fails (S:=S) (G:=G)
  unfold grade
  split
  · rename_i z
    rw [z] at b
    exact ⟨by decide,b,fun i h => by omega⟩
  rename_i v
  have d : DenseOK S G := passes (by omega : 0 < score S G)
  split
  · rename_i h
    refine ⟨by omega,?_,?_⟩
    · generalize score S G = m at b v ⊢
      cases m with
      | zero => contradiction
      | succ t => exact b
    intro i lt
    rcases i with _|_|i
    · exact d
    · exact h
    exact passes (by omega : i+1 < score S G)
  rename_i n
  exact ⟨by decide,n,fun i h => by rw [show i=0 by omega];exact d⟩

theorem seven_ceiling (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (ix : i ≤ 6) (bad : ¬ test S G i) : Cap S G (value i) := by
  rcases i with _|_|i
  · exact dense_cap sym loop bad
  · refine ⟨1001,by decide,?_⟩
    filter_upwards [eventually_ge_atTop 1] with k hk
    simpa [value] using deep_bound (S:=S) loop bad hk
  exact ceiling sym loop cy (by omega : i+1 ≤ 5) bad

theorem seven_bound (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) : Cap S G (value (grade S G)) :=
  seven_ceiling sym loop cy first_failure.1 first_failure.2.1

theorem seven_floor (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (ix : i ≤ 6) (a : Floor S G (value i)) :
    i ≤ grade S G ∧ ∀ j < i, test S G j := by
  have lb : i ≤ grade S G := by
    by_contra! q
    obtain ⟨L,l,p⟩ := a
    obtain ⟨D,_,r⟩ := seven_bound sym loop cy
    obtain ⟨k,hk,⟨N,m,t⟩,z⟩ := (p.and (r.and (strict q ix (L*D)))).exists
    rw [Nat.cast_mul,mul_assoc] at z
    exact not_le_of_gt z ((hk _ m.1).trans (mul_le_mul_of_nonneg_left t (by positivity)))
  exact ⟨lb,fun j h => first_failure.2.2 j (h.trans_le lb)⟩

theorem seven_exact (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (ix : i ≤ 6) (bad : ¬ test S G i) (a : Floor S G (value i)) :
    grade S G = i ∧ Hinge.Order S G (value i) := by
  have l := (seven_floor sym loop cy ix a).1
  have h := le_of_not_gt (fun t : i < grade S G => bad (first_failure.2.2 i t))
  obtain ⟨L,p,r⟩ := a
  obtain ⟨D,d,g⟩ := seven_ceiling sym loop cy ix bad
  refine ⟨le_antisymm h l,L,D,p,d,?_⟩
  filter_upwards [r,g] with k low q
  obtain ⟨N,m,t⟩ := q
  exact ⟨N,m,low _ m.1,t⟩

theorem retained (sym : ∀ x y, G x y → G y x) (loop : ∀ x, ¬ G x x)
    (cy : Graph.HasCycle G S) (o : Hinge.Order S G (price (score S G))) :
    Hinge.Order S G (value (grade S G)) := by
  unfold grade
  have b := score_le (S:=S) (G:=G)
  generalize score S G = m at o b ⊢
  cases m with
  | zero => exact o
  | succ m =>
    have f : Floor S G (value (m+2)) := order_floor o
    have t := (seven_floor sym loop cy (by omega : m+2 ≤ 6) f).2 1 (by omega)
    rw [if_neg (Nat.succ_ne_zero _),if_pos (show UniqueDeep S G from t)]
    exact o

end Rainbow.Core88
