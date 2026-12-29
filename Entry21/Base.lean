import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
namespace Entry21
open Real Finset Filter Topology
noncomputable section

def w (n : ℕ) (x : ℝ) (k : ℕ) := x^k * (n.choose k : ℝ) / (1+x)^n
def u (n : ℕ) (x : ℝ) := n*x/(1+x)
def moment (n : ℕ) (x : ℝ) (m : ℕ) :=
  ∑ k ∈ range (n+1), w n x k * ((k:ℝ)-u n x)^m
def h (n : ℕ) (x : ℝ) (m : ℕ) := moment n x m / m.factorial

theorem mgf (n : ℕ) (x a : ℝ) :
    (∑ k ∈ range (n+1), w n x k * exp (((k:ℝ)-u n x)*a)) =
    exp (-(u n x*a)) * ((1+x*exp a)/(1+x))^n := by
  rw [div_pow, add_comm 1 (x * exp a), add_pow, div_eq_mul_inv, sum_mul, mul_sum]
  apply sum_congr rfl
  intro k _
  rw [sub_mul, sub_eq_add_neg, Real.exp_add, Real.exp_nat_mul, mul_pow, one_pow]
  unfold w
  ring

theorem exponential (a : ℝ) :
    HasSum (fun j : ℕ => a^j/(j.factorial:ℝ)) (exp a) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp ℝ a

theorem moment_series (n : ℕ) (x a : ℝ) :
    HasSum (fun m => h n x m * a^m)
      (exp (-(u n x*a)) * ((1+x*exp a)/(1+x))^n) := by
  rw [← mgf]
  have H := hasSum_sum (s := range (n+1)) (fun k _ =>
    (exponential (((k:ℝ)-u n x)*a)).mul_left (w n x k))
  convert H using 1
  funext m
  simp only [h, moment, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intros
  rw [mul_pow]
  ring

/-- Taylor data about u, required only at the sample points. -/
theorem grouped (n : ℕ) (x : ℝ) (f : ℝ → ℝ) (jet : ℕ → ℝ)
    (ht : ∀ k ∈ range (n+1), HasSum (fun m : ℕ =>
      jet m * ((k:ℝ)-u n x)^m / m.factorial) (f k)) :
    HasSum (fun m => h n x m * jet m) (∑ k ∈ range (n+1), w n x k * f k) := by
  have H := hasSum_sum (s := range (n+1)) (fun k hk => (ht k hk).mul_left (w n x k))
  convert H using 1
  funext m
  simp only [h, moment, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intros
  ring

end
end Entry21
