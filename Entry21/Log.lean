import Entry21.Base
namespace Entry21
open Real Finset Filter Topology
noncomputable section

def term (x a : ℝ) (k m : ℕ) :=
  -((-x)^(k+1)) / ((k:ℝ)+1) * ((((k:ℝ)+1)*a)^m / m.factorial)
def L (x : ℝ) (m : ℕ) := ∑' k, term x 1 k m

theorem row (x a : ℝ) (k : ℕ) :
    HasSum (term x a k) (-((- (x * exp a))^(k+1)) / ((k:ℝ)+1)) := by
  unfold term
  convert (exponential (((k:ℝ)+1)*a)).mul_left (-((-x)^(k+1)) / ((k:ℝ)+1)) using 1
  rw [← Nat.cast_add_one, exp_nat_mul, ← neg_mul, mul_pow]
  ring

theorem logs {x a : ℝ} (hx : 0 < x) (ha : x*exp a < 1) :
    HasSum (fun k : ℕ => -((- (x * exp a))^(k+1)) / ((k:ℝ)+1))
      (log (1+x*exp a)) := by
  have h : |-(x*exp a)| < 1 := by rw [abs_neg, abs_of_pos (by positivity)]; exact ha
  simpa only [neg_div, sub_neg_eq_add, neg_neg] using
    (Real.hasSum_pow_div_log_of_abs_lt_one h).neg

theorem absolute {x a : ℝ} (hx : 0 < x) (ha : x*exp |a| < 1) :
    Summable (fun p : ℕ × ℕ => term x a p.1 p.2) := by
  rw [← summable_abs_iff]
  apply (summable_prod_of_nonneg (fun _ => abs_nonneg _)).2
  have E (k : ℕ) : HasSum (fun m => |term x a k m|)
      (|-((- (x * exp |a|))^(k+1)) / ((k:ℝ)+1)|) := by
    have t := (exponential (((k:ℝ)+1)*|a|)).mul_left
      (x^(k+1) / ((k:ℝ)+1))
    convert t using 1
    · funext m
      simp only [term, abs_mul, abs_div, abs_neg, abs_pow, abs_of_pos hx,
        abs_of_pos (show 0 < (k:ℝ)+1 by positivity),
        abs_of_pos (show 0 < (m.factorial:ℝ) by positivity)]
    · rw [abs_div, abs_neg, abs_pow, abs_neg, abs_of_pos (show 0 < x * exp |a| by positivity),
        abs_of_pos (show 0 < (k:ℝ)+1 by positivity), ← Nat.cast_add_one, exp_nat_mul, mul_pow]
      ring
  refine ⟨fun k => (E k).summable, ?_⟩
  simp_rw [(E _).tsum_eq]
  exact summable_abs_iff.mpr (logs hx ha).summable

theorem log_series {x a : ℝ} (hx : 0 < x) (ha : x*exp |a| < 1) :
    HasSum (fun m => L x m * a^m) (log (1+x*exp a)) := by
  have h := absolute hx ha
  have hl := logs hx (lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (le_abs_self a)) hx.le) ha)
  have hs : Summable (fun p : ℕ × ℕ => term x a p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr h
  have eq : (∑' m, ∑' k, term x a k m) = log (1+x*exp a) := by
    rw [Summable.tsum_comm (f := term x a) h]
    simp_rw [(row x a _).tsum_eq]
    exact hl.tsum_eq
  rw [← eq]
  apply hs.prod.hasSum.congr_fun
  intro m
  unfold L
  rw [← tsum_mul_right]
  apply tsum_congr
  intro k
  simp only [term, mul_one, mul_pow]
  ring
end
end Entry21
