import Entry21.Normalization

namespace Entry21
open Real
noncomputable section

theorem expTail {x B : ℝ} (hx : 0 < x) (hB : x * exp B < 1) (a : ℂ) :
    Summable (fun k : ℕ => ‖weight x a k‖ * exp (k * B)) := by
  apply ((rawSummable (show 0 < x * exp B by positivity) hB a).norm.div_const
    ‖mass x a‖).congr
  intro k
  rw [weight,rawScale (x * exp B), rawScale x,norm_div,norm_mul,norm_mul,
    norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (show 0 < x * exp B by positivity),abs_of_pos hx,mul_pow,exp_nat_mul]
  ring

/-- A sufficient condition for absolute interchange on the infinite lattice. -/
theorem complexEntire {x B C : ℝ} (hx : 0 < x) (hx1 : x < 1) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hB : x * exp B < 1) (a z : ℂ)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (hj : ∀ m, ‖iteratedDeriv m f z‖ ≤ C * B^m) :
    Summable (fun k : ℕ => weight x a k * f (z+k-center x a)) ∧
    HasSum (fun m => stagesC x a m m * iteratedDeriv m f z)
      (∑' k : ℕ, weight x a k * f (z+k-center x a)) := by
  let u := center x a
  let F := fun k m : ℕ => weight x a k * ((k:ℂ)-u)^m *
    (iteratedDeriv m f z / m.factorial)
  let G := fun p : ℕ × ℕ => ‖weight x a p.1‖ * C *
    (((p.1:ℝ)+‖u‖)*B)^p.2 / p.2.factorial
  have rowG (k : ℕ) : HasSum (fun m => G (k,m))
      (‖weight x a k‖ * C * exp (((k:ℝ)+‖u‖)*B)) := by
    apply ((exponential (((k:ℝ)+‖u‖)*B)).mul_left (‖weight x a k‖ * C)).congr_fun
    intro m
    unfold G
    ring
  have sg : Summable G := by
    apply (summable_prod_of_nonneg (f := G) (by intro p; unfold G; positivity)).mpr
    refine ⟨fun k => (rowG k).summable, ?_⟩
    simp_rw [(rowG _).tsum_eq]
    apply ((expTail hx hB a).mul_right (C * exp (‖u‖*B))).congr
    intro k
    rw [add_mul,exp_add]
    ring
  have s : Summable (Function.uncurry F) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ sg
    rintro ⟨k,m⟩
    simp only [Function.uncurry,F,G,norm_mul,norm_div,norm_pow,Complex.norm_natCast,mul_pow]
    have e := norm_sub_le (k:ℂ) u
    rw [Complex.norm_natCast] at e
    calc
      _ ≤ ‖weight x a k‖ * ((k:ℝ)+‖u‖)^m * (C * B^m / m.factorial) := by
        gcongr
        exact hj m
      _ = _ := by ring
  have rows (k : ℕ) : (∑' m, F k m) = weight x a k * f (z+k-u) := by
    let y := z+k-u
    have h : y ∈ Metric.ball z (dist y z + 1) := Metric.mem_ball.mpr (by linarith)
    apply HasSum.tsum_eq
    apply ((Complex.hasSum_taylorSeries_on_ball hf.differentiableOn h).mul_left
      (weight x a k)).congr_fun
    intro m
    simp only [F,y,smul_eq_mul]
    ring
  have cols (m : ℕ) : (∑' k, F k m) = stagesC x a m m * iteratedDeriv m f z := by
    have h := ((complexMoment hx hx1 a m m le_rfl).mul_right
      (iteratedDeriv m f z / m.factorial)).tsum_eq
    have d : (m.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
    refine h.trans ?_
    field_simp
    ring
  have s' : Summable (fun p : ℕ × ℕ => F p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr s
  constructor
  · exact s.prod.congr rows
  · have e := s'.prod.hasSum
    change HasSum (fun m => ∑' k, F k m) (∑' m, ∑' k, F k m) at e
    rw [Summable.tsum_comm (f := F) s] at e
    simp_rw [cols,rows] at e
    exact e
end
end Entry21
