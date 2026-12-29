import Entry21.Uniform
import Entry21.ComplexStage
import Mathlib.Analysis.Calculus.SmoothSeries
namespace Entry21
open Real Finset Filter Topology
noncomputable section

theorem differentiate (v : ℕ → ℝ) (N : ℕ) {C B : ℝ}
    (hc : 0 ≤ C) (hb : 0 ≤ B) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (y : ℂ) (h : ∀ m, ‖iteratedDeriv m f y‖ ≤ C*B^m) (j : ℕ) :
    iteratedDeriv j (approx v f N) =
      fun z => ∑' m, (stage v N m : ℂ) * iteratedDeriv (j+m) f z := by
  induction j with
  | zero => funext z; simp [approx]
  | succ j ih =>
    rw [iteratedDeriv_succ,ih]
    funext z
    let R := ‖z-y‖ + 1
    have hz : z ∈ Metric.ball y R := by rw [Metric.mem_ball, dist_eq_norm]; unfold R; linarith
    let g := fun (i m : ℕ) (w : ℂ) => (stage v N m : ℂ) * iteratedDeriv (i+m) f w
    let q := fun i m : ℕ => |stage v N m * B^m| * (C*B^i*exp (R*B))
    have sq (i : ℕ) : Summable (q i) :=
      (evalStage v N B).summable.abs.mul_right _
    have bd (i m : ℕ) (w : ℂ) (hw : w ∈ Metric.ball y R) : ‖g i m w‖ ≤ q i m := by
      rw [Metric.mem_ball,dist_eq_norm] at hw
      unfold g q
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hb]
      have l := (shifted hf y w h (i+m)).trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hw.le hb)) (by positivity))
      apply (mul_le_mul_of_nonneg_left l (abs_nonneg (stage v N m))).trans_eq
      rw [pow_add]
      ring
    have d (m : ℕ) (w : ℂ) (_hw : w ∈ Metric.ball y R) :
        HasDerivAt (g j m) (g (j+1) m w) w := by
      have H (i : ℕ) : Differentiable ℂ (iteratedDeriv i f) := by
        induction i with
        | zero => simpa using hf
        | succ i hi =>
          rw [iteratedDeriv_succ]
          exact fun t => (hi.analyticAt t).deriv.differentiableAt
      unfold g
      rw [show j+1+m=j+m+1 by omega,iteratedDeriv_succ]
      exact ((H (j+m) w).hasDerivAt.const_mul _)
    exact (hasDerivAt_tsum_of_isPreconnected (sq (j+1)) Metric.isOpen_ball
      (convex_ball y R).isPreconnected d (bd (j+1)) hz
      (Summable.of_norm_bounded _ (sq j) (fun m => bd j m z hz)) hz).deriv

theorem recursion (v : ℕ → ℝ) (N : ℕ) {C B : ℝ} (hc : 0 ≤ C) (hb : 0 ≤ B)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (y : ℂ)
    (h : ∀ m, ‖iteratedDeriv m f y‖ ≤ C*B^m) (z : ℂ) :
    HasSum (fun j : ℕ => (v N : ℂ)^j / j.factorial *
      iteratedDeriv ((N+2)*j) (approx v f N) z) (approx v f (N+1) z) := by
  have bound (m : ℕ) : ‖iteratedDeriv m f z‖ ≤ C * exp (‖z-y‖*B) * B^m :=
    (shifted hf y z h m).trans_eq (by ring)
  apply (writtenC v (fun m => iteratedDeriv m f z) N hb bound).congr_fun
  intro j
  rw [differentiate v N hc hb hf y h]
  rfl

theorem initial (v : ℕ → ℝ) (f : ℂ → ℂ) : approx v f 0 = f := by
  funext z
  unfold approx
  rw [tsum_eq_single 0]
  · simp [stage]
  · intro m hm
    simp [stage, Ne.symm hm]
end
end Entry21
