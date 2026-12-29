import Entry21.Log
namespace Entry21
open Real Finset Filter Topology
noncomputable section

theorem Lzero (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : L x 0 = log (1+x) := by
  have h := logs hx (a := 0) (by simpa using hx1)
  simpa [L,term] using h.tsum_eq

theorem Lone (x : ℝ) (hx : 0 < x) (hx1 : x < 1) : L x 1 = x/(1+x) := by
  have h := (hasSum_geometric_of_abs_lt_one
    (show |-x| < 1 by simpa [abs_of_pos hx])).mul_left x
  rw [sub_neg_eq_add, ← div_eq_mul_inv] at h
  apply HasSum.tsum_eq
  apply h.congr_fun
  intro k
  simp only [term, mul_one, pow_one, Nat.factorial_one, Nat.cast_one, div_one, pow_succ]
  field_simp
  ring

def c (n : ℕ) (x : ℝ) (r : ℕ) := n * L x r

theorem symbol (n : ℕ) {x a : ℝ} (hx : 0 < x) (ha : x*exp |a| < 1) :
    HasSum (fun r : ℕ => c n x (r+2)*a^(r+2))
      ((n:ℝ)*log ((1+x*exp a)/(1+x)) - u n x*a) := by
  have h1 : x < 1 := lt_of_le_of_lt (le_mul_of_one_le_right hx.le
    (Real.one_le_exp_iff.mpr (abs_nonneg a))) ha
  have H := (log_series hx ha).mul_left (n:ℝ)
  simp only [← mul_assoc] at H
  unfold c
  apply (hasSum_nat_add_iff (f := fun r => (n:ℝ)*L x r*a^r) 2).mpr
  convert H using 1
  rw [sum_range_succ, sum_range_succ, sum_range_zero, Lzero x hx h1, Lone x hx h1,
    Real.log_div (by positivity) (by positivity)]
  unfold u
  ring

theorem exponential_test (n : ℕ) {x a : ℝ} (hx : 0 < x) (ha : x*exp |a| < 1) :
    Tendsto (fun N => ∏ r ∈ range N, exp (c n x (r+2)*a^(r+2))) atTop
      (𝓝 (∑ k ∈ range (n+1), w n x k * exp (((k:ℝ)-u n x)*a))) := by
  have h := (Real.continuous_exp.tendsto _).comp (symbol n hx ha).tendsto_sum_nat
  simp only [Function.comp_def, Real.exp_sum, sub_eq_add_neg, exp_add,
    Real.exp_nat_mul, Real.exp_log (show 0 < (1+x*exp a)/(1+x) by positivity)] at h
  rw [mgf, mul_comm (exp _)]
  exact h

end
end Entry21
