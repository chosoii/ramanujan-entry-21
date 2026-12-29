import Entry21.Main
namespace Entry21
open Real Finset Filter Topology
noncomputable section

theorem shifted {f : ℂ → ℂ} (hf : Differentiable ℂ f) {C B : ℝ}
    (u z : ℂ)
    (h : ∀ m, ‖iteratedDeriv m f u‖ ≤ C*B^m) (m : ℕ) :
    ‖iteratedDeriv m f z‖ ≤ C*B^m*exp (‖z-u‖*B) := by
  have hd : Differentiable ℂ (iteratedDeriv m f) := by
    induction m with
    | zero => simpa using hf
    | succ m ih =>
      rw [iteratedDeriv_succ]
      exact fun t => (ih.analyticAt t).deriv.differentiableAt
  apply (Complex.hasSum_taylorSeries_of_entire hd u z).norm_le_of_bounded
    ((exponential (‖z-u‖*B)).mul_left (C*B^m))
  intro j
  have he : iteratedDeriv j (iteratedDeriv m f) = iteratedDeriv (j+m) f := by
    simp only [iteratedDeriv_eq_iterate,Function.iterate_add_apply]
  rw [he, smul_eq_mul,smul_eq_mul,norm_mul,norm_inv,Complex.norm_natCast,
    norm_mul,norm_pow]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h (j+m))
    (by positivity : 0 ≤ ‖z-u‖^j)) (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹)).trans_eq
  rw [pow_add,mul_pow]
  ring

def approx (v : ℕ → ℝ) (f : ℂ → ℂ) (N : ℕ) (z : ℂ) :=
  ∑' m, (stage v N m : ℂ)*iteratedDeriv m f z

def avg (n : ℕ) (x : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  ∑ k ∈ range (n+1), (w n x k : ℂ)*f (z+k-u n x)

theorem shiftedSum (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun m => (stable (V n x) m : ℂ)*iteratedDeriv m f z) (avg n x f z) := by
  have H := hasSum_sum (s := range (n+1)) (fun k _ =>
    (Complex.hasSum_taylorSeries_of_entire hf z (z+k-u n x)).mul_left (w n x k : ℂ))
  apply H.congr_fun
  intro m
  rw [identify n hx hx1]
  simp only [h,moment,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast,
    div_eq_mul_inv,sum_mul,smul_eq_mul]
  apply sum_congr rfl
  intros
  ring

theorem uniform (n : ℕ) {x C B : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hB : B < rho x)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (h : ∀ m, ‖iteratedDeriv m f (u n x)‖ ≤ C*B^m) (A : ℝ) :
    TendstoUniformlyOn (approx (V n x) f) (avg n x f) atTop
      (Metric.closedBall (u n x : ℂ) A) := by
  let v := V n x
  let K := C * exp (A*B)
  let M := fun m => stable (fun i => |v i|) m * B^m * K
  have ms : Summable M := (majorant v B hb (summableV n hx hx1 hb hB)).mul_right K
  have mp : ∀ m, 0 ≤ M m := fun m => mul_nonneg
    (mul_nonneg (posStage _ (fun i => abs_nonneg (v i)) m m) (pow_nonneg hb m))
    (by unfold K; positivity)
  let E := fun N m : ℕ => if m ≤ N then (0:ℝ) else 2*M m
  have el : ∀ N m, |E N m| ≤ 2*M m := by
    intro N m
    have p := mp m
    unfold E
    split
    · rw [abs_zero]; positivity
    · exact le_of_eq (abs_of_nonneg (by positivity))
  have te : Tendsto (fun N => ∑' m, E N m) atTop (𝓝 0) := by
    have l := tendsto_tsum_of_dominated_convergence (f := E) (g := fun _ => 0)
      (𝓕 := atTop) (ms.mul_left 2)
      (fun m => tendsto_const_nhds.congr' (by
        filter_upwards [eventually_ge_atTop m] with N hN
        simp [E,hN])) (Eventually.of_forall (fun N m => by rw [Real.norm_eq_abs];exact el N m))
    simpa using l
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [te.eventually (gt_mem_nhds he)] with N hN
  intro z hz
  have bound (j m : ℕ) : ‖(stage v j m : ℂ)*iteratedDeriv m f z‖ ≤ M m := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have t := shifted hf (u n x) z h m
    rw [Metric.mem_closedBall,dist_eq_norm] at hz
    have tt := t.trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hb)) (by positivity))
    apply (mul_le_mul (dominate v j m) tt (norm_nonneg _) ((abs_nonneg _).trans (dominate v j m))).trans_eq
    unfold M K
    ring
  have s := Summable.of_norm_bounded M ms (bound N)
  have se := Summable.of_norm_bounded _ (ms.mul_left 2)
    (f := E N) (fun m => by rw [Real.norm_eq_abs]; exact el N m)
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (((shiftedSum n hx hx1 hf z).sub s.hasSum).norm_le_of_bounded se.hasSum ?_) hN
  intro m
  unfold E
  split
  · rename_i hm
    simp [v, fixed _ _ _ hm]
  · exact (norm_sub_le _ _).trans ((add_le_add (bound m m) (bound N m)).trans_eq (by ring))
end
end Entry21
