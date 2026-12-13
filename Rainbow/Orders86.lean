import Rainbow.Limit86
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open Finset Filter
namespace Rainbow.Long
open Nested
variable {k n m : ℕ}
noncomputable def seventh (k : ℕ) := (k:ℝ)^((1:ℝ)/7)
noncomputable def eighth (k : ℕ) := (k:ℝ)^((8:ℝ)/7)

lemma seventh_pow (k : ℕ) : seventh k ^ 7 = (k:ℝ) := by
  unfold seventh
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

lemma eighth_eq (k : ℕ) : eighth k = k*seventh k := by
  unfold eighth seventh
  rw [show (8:ℝ)/7=1+1/7 by norm_num, Real.rpow_add_of_nonneg (by positivity)
    (by norm_num) (by norm_num), Real.rpow_one]

lemma seventh_one (hk : 1 ≤ k) : 1 ≤ seventh k :=
  Real.one_le_rpow (by exact_mod_cast hk) (by norm_num)

theorem marked6 (hk : 1 ≤ k) (hn : 1000*eighth k ≤ n) (e : Fin k → ℕ)
    (he : (∑ i, e i) = n.choose 2) :
    ∃ c : Fin n → Fin n → Fin k, Matches e c ∧
      ∃ Y Z j q p, Border c univ Y Z j q p := by
  let r := ⌈seventh k⌉₊
  have one := seventh_one hk
  have ceil : seventh k ≤ r := Nat.le_ceil _
  have pr : 1 ≤ r := by exact_mod_cast one.trans ceil
  have ru : (r:ℝ) ≤ 2*seventh k := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ seventh k)]
  have a : k ≤ r^7 := by
    have l := pow_le_pow_left₀ (by linarith : 0 ≤ seventh k) ceil 7
    rw [seventh_pow] at l
    exact_mod_cast l
  have b : r^7 ≤ 128*k := by
    have l := pow_le_pow_left₀ (Nat.cast_nonneg r) ru 7
    rw [mul_pow,seventh_pow] at l
    norm_num at l
    exact_mod_cast l
  have big : 500*k*r ≤ n := by
    rw [eighth_eq] at hn
    exact_mod_cast (show 500*(k:ℝ)*r ≤ n by
      linarith only [hn,mul_le_mul_of_nonneg_left ru (Nat.cast_nonneg k)])
  exact design6 hk pr a b big e he

end Rainbow.Long
