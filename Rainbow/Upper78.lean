import Rainbow.Obstruct78
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Finset Filter
namespace Rainbow.Nested

variable {k n m : ℕ}
noncomputable def fifth (k : ℕ) := (k:ℝ)^((1:ℝ)/5)
noncomputable def sixth (k : ℕ) := (k:ℝ)^((6:ℝ)/5)

lemma fifth_pow (k : ℕ) : fifth k ^ 5 = (k:ℝ) := by
  unfold fifth
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma sixth_eq (k : ℕ) : sixth k = k*fifth k := by
  unfold sixth fifth
  rw [show (6:ℝ)/5=1+1/5 by norm_num, Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num), Real.rpow_one]

lemma fifth_one (hk : 1 ≤ k) : 1 ≤ fifth k :=
  Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

theorem marked (hk : 1 ≤ k) (hn : 200*sixth k ≤ n) (e : Fin k → ℕ)
    (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y j p, Mark c univ Y j p := by
  let r := ⌈fifth k⌉₊
  have one := fifth_one hk
  have ceil : fifth k ≤ r := Nat.le_ceil _
  have pr : 1 ≤ r := by exact_mod_cast one.trans ceil
  have ru : (r:ℝ) ≤ 2*fifth k := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ fifth k)]
  have a : k ≤ r^5 := by
    have l := pow_le_pow_left₀ (by linarith : 0 ≤ fifth k) ceil 5
    rw [fifth_pow] at l
    exact_mod_cast l
  have b : r^5 ≤ 32*k := by
    have l := pow_le_pow_left₀ (Nat.cast_nonneg r) ru 5
    rw [mul_pow,fifth_pow] at l
    norm_num at l
    exact_mod_cast l
  have big : 100*k*r ≤ n := by
    rw [sixth_eq] at hn
    exact_mod_cast (show 100*(k:ℝ)*r ≤ n by
      linarith only [hn,mul_le_mul_of_nonneg_left ru (Nat.cast_nonneg k)])
  exact design hk pr a b big e he

end Rainbow.Nested
