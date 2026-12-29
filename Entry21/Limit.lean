import Entry21.Stages
namespace Entry21
open Real Finset Filter Topology
noncomputable section

theorem majorant (v : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hs : Summable (fun r => |v r| * B^(r+2))) :
    Summable (fun m => stable (fun i => |v i|) m * B^m) := by
  let w := fun i => |v i|
  have hp := posStage w (fun _ => abs_nonneg _)
  apply summable_of_sum_range_le (c := exp (∑' r, |v r| * B^(r+2)))
    (fun m => mul_nonneg (hp m m) (pow_nonneg hb m))
  intro N
  have h := evalStage w N B
  have hh := h.summable.sum_le_tsum (range N) (fun i _ =>
    mul_nonneg (hp N i) (pow_nonneg hb i))
  rw [h.tsum_eq, ← Real.exp_sum] at hh
  refine le_trans (le_of_eq ?_) (hh.trans (Real.exp_le_exp.mpr
    (hs.sum_le_tsum _ (fun i _ => by positivity))))
  exact sum_congr rfl (fun k hk => by rw [fixed w k N (mem_range.mp hk).le]; rfl)

theorem jetLimit (v J : ℕ → ℝ) {C B : ℝ} (hb : 0 ≤ B)
    (hs : Summable (fun r => |v r| * B^(r+2))) (hJ : ∀ m, |J m| ≤ C*B^m) :
    Tendsto (fun N => ∑' m, stage v N m * J m) atTop (𝓝 (∑' m, stable v m * J m)) := by
  apply tendsto_tsum_of_dominated_convergence ((majorant v B hb hs).mul_left C)
  · intro m
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with N hn
    rw [fixed v m N hn]
  · apply Eventually.of_forall
    intro N m
    rw [Real.norm_eq_abs, abs_mul, mul_left_comm C]
    exact mul_le_mul (dominate v N m) (hJ m) (abs_nonneg _) (le_trans (abs_nonneg _) (dominate v N m))

def V (n : ℕ) (x : ℝ) (i : ℕ) := c n x (i+2)
theorem identify (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    stable (V n x) = h n x := by
  let f := fun a => exp (-(u n x*a)) * ((1+x*exp a)/(1+x))^n
  have H : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (h n x)) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    apply Eventually.of_forall
    intro a
    simpa [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,mul_comm,f] using moment_series n x a
  have G : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ (stable (V n x))) 0 := by
    apply hasFPowerSeriesAt_iff.mpr
    have ne : ∀ᶠ a : ℝ in 𝓝 0, x*exp |a| < 1 :=
      (continuous_const.mul (Real.continuous_exp.comp continuous_abs)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hx1))
    filter_upwards [ne] with a ha
    have S : Summable (fun r => |V n x r| * |a|^(r+2)) := by
      have T := (symbol n hx ha).summable.abs
      simpa only [abs_mul,abs_pow,V] using T
    have t := jetLimit (V n x) (fun m => a^m) (C := 1) (abs_nonneg _) S
      (fun m => by simp [abs_pow])
    simp_rw [(evalStage (V n x) _ a).tsum_eq] at t
    have l := exponential_test n hx ha
    rw [mgf] at l
    have e : (∑' m, stable (V n x) m * a^m) = f a := tendsto_nhds_unique t l
    have s : Summable (fun m => stable (V n x) m * a^m) := by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (majorant _ _ (abs_nonneg _) S)
      intro m
      rw [Real.norm_eq_abs,abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_right (dominate (V n x) m m) (by positivity)
    rw [zero_add, ← e]
    apply s.hasSum.congr_fun
    intro m
    simp [FormalMultilinearSeries.coeff_ofScalars, mul_comm]
  exact FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
    (G.eq_formalMultilinearSeries H)
end
end Entry21
