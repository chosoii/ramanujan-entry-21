import Entry21.Main
namespace Entry21
open Finset Filter Topology
noncomputable section

def path (n : ℕ) (x : ℝ) (f : ℂ → ℂ) (t : ℂ) :=
  ∑ k ∈ range (n+1), (w n x k : ℂ) * f (u n x + t*(k-u n x : ℂ))

theorem endpoint (n : ℕ) (x : ℝ) (f : ℂ → ℂ) :
    path n x f 1 = ∑ k ∈ range (n+1), (w n x k : ℂ) * f k := by
  simp [path]

theorem continuation (n : ℕ) (x : ℝ) {f : ℂ → ℂ} {U : Set ℂ}
    (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (h : ∀ k ∈ range (n+1), ∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 →
      (u n x : ℂ)+t*(k-u n x : ℂ) ∈ U) :
    ∃ D : Set ℂ, IsOpen D ∧ (∀ t : ℝ, t ∈ Set.Icc (0:ℝ) 1 → (t:ℂ) ∈ D) ∧
      AnalyticOnNhd ℂ (path n x f) D := by
  let g := fun (k : ℕ) (t : ℂ) => (u n x : ℂ)+t*(k-u n x : ℂ)
  let D := ⋂ k ∈ range (n+1), g k ⁻¹' U
  have op : IsOpen D := isOpen_biInter_finset (fun k _ => hu.preimage (by unfold g; fun_prop))
  refine ⟨D,op,fun t ht => Set.mem_iInter₂.mpr (fun k hk => h k hk t ht),?_⟩
  apply DifferentiableOn.analyticOnNhd _ op
  unfold path
  apply DifferentiableOn.sum
  intro k hk
  exact (differentiableOn_const _).mul (hf.comp (show DifferentiableOn ℂ (g k) D by unfold g; fun_prop)
    (fun _ ht => Set.mem_iInter₂.mp ht k hk))

theorem germ (n : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    {f : ℂ → ℂ} {U : Set ℂ} (hu : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (h : (u n x : ℂ) ∈ U) :
    ∀ᶠ t in 𝓝 (0:ℂ), HasSum (fun m => (stable (V n x) m : ℂ) *
      iteratedDeriv m f (u n x) * t^m) (path n x f t) := by
  obtain ⟨R,hR,sub⟩ := Metric.isOpen_iff.mp hu _ h
  have hm : ∀ᶠ t in 𝓝 (0:ℂ), ∀ k ∈ range (n+1),
      (u n x : ℂ)+t*(k-u n x : ℂ) ∈ Metric.ball (u n x : ℂ) R := by
    apply (eventually_all_finset _).mpr
    intro k _
    have ct : Continuous (fun t : ℂ => (u n x : ℂ)+t*(k-u n x : ℂ)) := by fun_prop
    exact ct.continuousAt.eventually (Metric.isOpen_ball.mem_nhds (by simp [hR]))
  filter_upwards [hm] with t ht
  have H := hasSum_sum (s := range (n+1)) (fun k hk =>
    (Complex.hasSum_taylorSeries_on_ball (hf.mono sub) (ht k hk)).mul_left (w n x k : ℂ))
  apply H.congr_fun
  intro m
  rw [identify n hx hx1]
  simp only [Entry21.h,moment,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast,
    div_eq_mul_inv,sum_mul,smul_eq_mul]
  apply sum_congr rfl
  intros
  rw [add_sub_cancel_left,mul_pow]
  ring
end
end Entry21
