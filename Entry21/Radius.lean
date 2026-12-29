import Entry21.Limit
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
namespace Entry21
open Real Filter Topology
noncomputable section

def rho (x : ℝ) := √(log x ^ 2 + π ^ 2)
def F (x : ℝ) (z : ℂ) := Complex.log (1 + (x:ℂ)*Complex.exp z)

theorem disk {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    DifferentiableOn ℂ (F x) (Metric.ball 0 (rho x)) := by
  intro z hz
  have slit : 1 + (x:ℂ)*Complex.exp z ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    simp only [Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.exp_re,
      Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul, Complex.exp_im]
    by_cases h : |z.im| < π
    · by_cases he : z.im = 0
      · left; rw [he,Real.cos_zero]; positivity
      · exact Or.inr (mul_ne_zero hx.ne' (mul_ne_zero (exp_pos _).ne'
          (mt (Real.sin_eq_zero_iff_of_lt_of_lt (abs_lt.mp h).1 (abs_lt.mp h).2).mp he)))
    left
    have hh : z.re < -log x := by
      rw [Metric.mem_ball,dist_zero_right,rho] at hz
      have e := pow_lt_pow_left₀ hz (norm_nonneg z) (show 2 ≠ 0 by decide)
      rw [Complex.sq_norm,Complex.normSq_apply,Real.sq_sqrt (by positivity)] at e
      have hi := pow_le_pow_left₀ pi_pos.le (le_of_not_gt h) 2
      rw [sq_abs] at hi
      by_contra! h'
      nlinarith [log_neg hx hx1]
    have l := exp_lt_exp.mpr hh
    rw [exp_neg,exp_log hx,← one_div,lt_div_iff₀ hx] at l
    nlinarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos z.im)
      (mul_nonneg hx.le (exp_pos z.re).le)]
  exact ((Complex.differentiableAt_log slit).comp z
    (differentiableAt_const _ |>.add (differentiableAt_const _ |>.mul
      (Complex.differentiableAt_exp)))).differentiableWithinAt

def realCoeff (f : ℂ → ℂ) (m : ℕ) :=
  ((m.factorial:ℂ)⁻¹ * iteratedDeriv m f 0).re

theorem realTaylor {f : ℂ → ℂ} {R a : ℝ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R)) (ha : |a| < R) :
    HasSum (fun m => realCoeff f m * a^m) (f a).re := by
  have hz : (a:ℂ) ∈ Metric.ball (0:ℂ) R := by simpa [Metric.mem_ball] using ha
  apply (Complex.reCLM.hasSum (Complex.hasSum_taylorSeries_on_ball hf hz)).congr_fun
  intro m
  simp only [realCoeff,smul_eq_mul,sub_zero,Complex.reCLM_apply]
  rw [mul_left_comm, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]

theorem larger {x a : ℝ} (hx : 0 < x) (hx1 : x < 1) (ha : |a| < rho x) :
    HasSum (fun m => L x m * a^m) (log (1+x*exp a)) := by
  have E (t : ℝ) : (F x t).re = log (1+x*exp t) := by
    have h := Complex.ofReal_log (show 0 ≤ 1+x*exp t by positivity)
    rw [Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul,Complex.ofReal_exp] at h
    rw [F, ← h,Complex.ofReal_re]
  let f := fun a => log (1+x*exp a)
  have H : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (L x)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    have ne : ∀ᶠ t : ℝ in 𝓝 0, x*exp |t| < 1 :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_abs)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hx1))
    filter_upwards [ne] with t ht
    simpa [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm,f] using log_series hx ht
  have G : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (realCoeff (F x))) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) ((abs_nonneg a).trans_lt ha)] with t ht
    have t0 : |t| < rho x := by simpa [Metric.mem_ball] using ht
    have g := realTaylor (disk hx hx1) t0
    rw [E] at g
    simpa [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm,f] using g
  rw [FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ (H.eq_formalMultilinearSeries G), ← E]
  exact realTaylor (disk hx hx1) ha

theorem summableV (n : ℕ) {x B : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hb : 0 ≤ B) (hB : B < rho x) : Summable (fun r => |V n x r| * B^(r+2)) := by
  have s := ((larger (a := B) hx hx1 (by rwa [abs_of_nonneg hb])).summable.mul_left
    (n:ℝ)).abs
  have t := (summable_nat_add_iff 2).mpr s
  simp only [V,c,abs_mul,abs_pow,abs_of_nonneg hb,mul_assoc] at t ⊢
  exact t
end
end Entry21
