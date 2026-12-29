import Entry21.Limit
namespace Entry21
open Real
noncomputable section

def Pterm (x : ℝ) (s k : ℕ) := (-1:ℝ)^k * ((k:ℝ)+1)^s * x^(k+1)

theorem pseries {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (s : ℕ) :
    HasSum (Pterm x s) (L x (s+1) * (s+1).factorial) := by
  let a := -log x / 2
  have pa : 0 < a := by unfold a; linarith [log_neg hx hx1]
  have ha : x * exp |a| < 1 := by
    rw [abs_of_pos pa,← lt_div_iff₀' hx,one_div,← exp_log (inv_pos.mpr hx),exp_lt_exp,log_inv]
    unfold a
    linarith [log_neg hx hx1]
  have hs : Summable (fun p : ℕ × ℕ => term x a p.2 p.1) :=
    (Equiv.prodComm ℕ ℕ).summable_iff.mpr (absolute hx ha)
  have hh := (hs.prod_factor (s+1)).div_const (a^(s+1))
  have hs1 : Summable (fun k => term x 1 k (s+1)) := by
    apply hh.congr
    intro k
    simp only [term,mul_one,mul_pow]
    field_simp
    ring
  apply (hs1.hasSum.mul_right _).congr_fun
  intro k
  unfold Pterm term
  rw [mul_one, pow_succ (-x), ← neg_one_mul x, mul_pow (-1),pow_succ ((k:ℝ)+1)]
  field_simp
  ring

theorem notation_eq (n r : ℕ) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    V n x r = n * (∑' k, Pterm x (r+1) k) / (r+2).factorial := by
  rw [(pseries hx hx1 (r+1)).tsum_eq]
  unfold V c
  rw [← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]
end
end Entry21
