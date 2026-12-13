import Rainbow.Upper78
import Rainbow.Scale
import Rainbow.Orders
import Rainbow.Power

namespace Rainbow.Core88
open Filter Canopy Nested ChainRate

/-- Increasing candidate ceilings. The final entry is the universal cycle bound. -/
noncomputable def price (i : ℕ) : ℕ → ℝ :=
  Nat.casesOn (motive := fun _ => ℕ → ℝ) i (Nat.cast) (fun r0 =>
    Nat.casesOn (motive := fun _ => ℕ → ℝ) r0 (sixth) (fun r1 =>
      Nat.casesOn (motive := fun _ => ℕ → ℝ) r1 (Canopy.rate) (fun r2 =>
        Nat.casesOn (motive := fun _ => ℕ → ℝ) r2 (ChainRate.rate) (fun r3 =>
          Nat.casesOn (motive := fun _ => ℕ → ℝ) r3 (cubeScale) (fun _ =>
            scale)))))

def Gap (f g : ℕ → ℝ) : Prop :=
  ∀ M : ℕ, ∀ᶠ k : ℕ in atTop, (M:ℝ)*f k < g k

lemma first_gap : Gap Nat.cast sixth := by
  intro M
  filter_upwards [eventually_gt_atTop (M^5)] with k h
  have pos : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have e : (M:ℝ) < fifth k := by
    by_contra! no
    have u := pow_le_pow_left₀ (show 0 ≤ fifth k by unfold fifth;positivity) no 5
    rw [fifth_pow] at u
    exact (not_le_of_lt h) (by exact_mod_cast u)
  rw [sixth_eq,mul_comm]
  exact mul_lt_mul_of_pos_left e pos

lemma second_gap : Gap sixth Canopy.rate := by
  intro M
  filter_upwards [eventually_gt_atTop (M^20)] with k h
  have kp : 0 < (k:ℝ) := by exact_mod_cast (by omega : 0 < k)
  have z : (M:ℝ)^20 < k := by exact_mod_cast h
  by_contra! no
  have u := pow_le_pow_left₀ (show 0 ≤ Canopy.rate k by unfold Canopy.rate;positivity) no 20
  have q : sixth k ^ 20 = (k:ℝ)^24 := by
    unfold sixth
    rw [← Real.rpow_mul_natCast kp.le]
    rw [show (6:ℝ)/5 * ↑(20:ℕ) = ↑(24:ℕ) by norm_num,Real.rpow_natCast]
  rw [mul_pow,q,show Canopy.rate k ^ 20 = (k:ℝ)^25 by
    rw [show 20 = 4*5 by decide,pow_mul,fourth,← pow_mul]] at u
  exact not_lt_of_ge u (by simpa only [← pow_succ'] using mul_lt_mul_of_pos_right z (show 0 < (k:ℝ)^24 by positivity))

lemma third_gap : Gap Canopy.rate ChainRate.rate := by
  intro M
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have rat : Tendsto (fun k : ℕ => (k:ℝ)/(Real.log k)^4) atTop atTop := by
    refine ((Real.tendsto_exp_div_pow_atTop 4).comp logs).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    simp only [Function.comp_apply,Real.exp_log (Nat.cast_pos.mpr hk)]
  filter_upwards [regular,rat.eventually (eventually_gt_atTop ((M:ℝ)^12))] with k g h
  have kp : 0 < (k:ℝ) := by exact_mod_cast g.pos
  have lp : 0 < Real.log k := by linarith only [g.lower]
  have z := (lt_div_iff₀ (by positivity : 0 < (Real.log k)^4)).mp h
  by_contra! no
  have u := pow_le_pow_left₀ (by linarith only [g.one] : 0 ≤ ChainRate.rate k) no 12
  have q : ChainRate.rate k ^ 12 * (Real.log k)^4 = (k:ℝ)^16 := by
    rw [ChainRate.rate,mul_pow,show unit k ^ 12 = (unit k ^ 3)^4 by ring,mul_assoc,← mul_pow,g.eq]
    ring
  rw [mul_pow,show Canopy.rate k ^ 12 = (k:ℝ)^15 by
    rw [show 12 = 4*3 by decide,pow_mul,fourth,← pow_mul]] at u
  have v := mul_le_mul_of_nonneg_right u (by positivity : 0 ≤ (Real.log k)^4)
  rw [q] at v
  linarith only [v,mul_lt_mul_of_pos_right z (by positivity : 0 < (k:ℝ)^15)]

lemma fourth_gap : Gap ChainRate.rate cubeScale := by
  intro M
  have logs : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [regular,logs.eventually (eventually_gt_atTop ((M:ℝ)^3))] with k g h
  have kp : 0 < (k:ℝ) := by exact_mod_cast g.pos
  have pp : 0 < ChainRate.rate k := by linarith only [g.one]
  have q : ChainRate.rate k ^ 3 * Real.log k = (k:ℝ)^4 := by
    rw [ChainRate.rate,mul_pow,mul_assoc,g.eq];ring
  by_contra! no
  have u := pow_le_pow_left₀ (show 0 ≤ cubeScale k by unfold cubeScale;positivity) no 3
  rw [cubeScale_pow,mul_pow,← q] at u
  exact not_lt_of_ge u (by rw [mul_comm];exact mul_lt_mul_of_pos_left h (by positivity))

lemma last_gap : Gap cubeScale scale := by
  intro M
  filter_upwards [grow_ratio (M+1),eventually_gt_atTop 0] with k h kp
  have pos : 0 < (k:ℝ) := by exact_mod_cast kp
  have q : 0 < cubeScale k := by unfold cubeScale;positivity
  linarith only [h,q]

theorem ordered {i j : ℕ} (ij : i < j) (bound : j ≤ 5) : Gap (price i) (price j) := by
  have step (v : ℕ) (h : v < 5) : Gap (price v) (price (v+1)) := by
    rcases (show v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 by omega) with rfl|rfl|rfl|rfl|rfl
    · exact first_gap
    · exact second_gap
    · exact third_gap
    · exact fourth_gap
    exact last_gap
  induction j with
  | zero => omega
  | succ j ih =>
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ ij) with h|rfl
    · intro M
      filter_upwards [ih h (by omega) M,step j (by omega) 1] with k a b
      exact a.trans (by simpa using b)
    exact step _ (by omega)

end Rainbow.Core88
