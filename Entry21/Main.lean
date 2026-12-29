import Entry21.Written
import Entry21.Counter
namespace Entry21
open Real Finset Filter Topology
noncomputable section

/-- A polynomial in Taylor coordinates about u, evaluated after translation. -/
theorem polynomial (n d N : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hN : d ≤ N) (J : ℕ → ℝ) (z : ℝ) :
    act (V n x) N (fun m => if m ≤ d then J m else 0) =
      ∑ k ∈ range (n+1), w n x k *
        (∑ m ∈ range (d+1), J m * ((z+k-u n x)-z)^m / m.factorial) := by
  unfold act
  rw [tsum_eq_sum (s := range (d+1))]
  · simp_rw [Finset.mul_sum]
    rw [sum_comm (s := range (n+1))]
    apply sum_congr rfl
    intro m hm
    have l := Nat.le_of_lt_succ (mem_range.mp hm)
    rw [if_pos l, fixed _ _ _ (l.trans hN),identify n hx hx1]
    simp only [h,moment,div_eq_mul_inv,sum_mul]
    apply sum_congr rfl
    intros
    ring
  · intro m hm
    simp [show ¬ m ≤ d by simpa using hm]

theorem analytic (n : ℕ) {x R : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hR : max (u n x) (n-u n x) < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball (u n x : ℂ) R)) :
    HasSum (fun m => (stable (V n x) m : ℂ) * iteratedDeriv m f (u n x))
      (∑ k ∈ range (n+1), (w n x k : ℂ) * f k) := by
  have hT (k : ℕ) (hk : k ∈ range (n+1)) : (k:ℂ) ∈ Metric.ball (u n x : ℂ) R := by
    have l : (k:ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    rw [Metric.mem_ball,dist_eq_norm,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_lt]
    have := lt_of_le_of_lt (le_max_left _ _) hR
    have := lt_of_le_of_lt (le_max_right _ _) hR
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
  have H := hasSum_sum (s := range (n+1)) (fun k hk =>
    (Complex.hasSum_taylorSeries_on_ball hf (hT k hk)).mul_left (w n x k : ℂ))
  apply H.congr_fun
  intro m
  rw [identify n hx hx1]
  simp only [h,moment,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_inv,Complex.ofReal_pow,Complex.ofReal_sub,Complex.ofReal_natCast,
    div_eq_mul_inv,sum_mul,smul_eq_mul]
  apply sum_congr rfl
  intros
  ring

theorem written_limit (n : ℕ) {x B C : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hb : 0 ≤ B) (hB : B < rho x) (J : ℕ → ℝ) (hJ : ∀ m, |J m| ≤ C*B^m)
    (f : ℝ → ℝ) (z : ℝ)
    (ht : ∀ k ∈ range (n+1), HasSum (fun m : ℕ =>
      J m * ((k:ℝ)-u n x)^m / m.factorial) (f (z+k-u n x))) :
    Tendsto (fun N => act (V n x) N J) atTop
      (𝓝 (∑ k ∈ range (n+1), w n x k * f (z+k-u n x))) := by
  have l := jetLimit (V n x) J hb (summableV n hx hx1 hb hB) hJ
  rw [identify n hx hx1, (grouped n x (fun y => f (z+y-u n x)) J ht).tsum_eq] at l
  exact l

end
end Entry21
