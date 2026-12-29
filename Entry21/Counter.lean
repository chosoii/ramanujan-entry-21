import Entry21.Limit
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.PSeries
namespace Entry21
open Real Finset
noncomputable section

theorem diverges {t : ℝ} (ht : 1 ≤ 4*t) :
    ¬ Summable (fun j : ℕ => (Nat.centralBinom j : ℝ) * t^j) := by
  intro hs
  apply Real.not_summable_one_div_natCast
  apply Summable.of_nonneg_of_le (fun i => by positivity) _ (hs.mul_left 2)
  intro i
  by_cases h : i = 0
  · simp [h]
  have hi : 0 < (i:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  have e : (4:ℝ)^i ≤ 2*i*(Nat.centralBinom i:ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom i (Nat.pos_of_ne_zero h)
  have hh := one_le_pow₀ ht (n := i)
  rw [mul_pow] at hh
  rw [div_le_iff₀ hi]
  exact (hh.trans (mul_le_mul_of_nonneg_right e (pow_nonneg (by linarith : 0 ≤ t) _))).trans_eq
    (by ring)

theorem first (v : ℕ → ℝ) : stable v 2 = v 0 := by
  norm_num [stable,stage,b,sum_range_succ,Nat.factorial]

theorem value : V 3 (1/2) 0 = 1/3 := by
  rw [← first (V 3 (1/2)),identify 3 (by norm_num) (by norm_num)]
  norm_num [h,moment,u,w,sum_range_succ,Nat.choose,Nat.factorial]

theorem example_diverges :
    ¬ Summable (fun j : ℕ => (Nat.centralBinom j : ℝ) * (V 3 (1/2) 0)^j) := by
  apply diverges
  rw [value]
  norm_num

def gaussianJet (m : ℕ) := b 1 2 m * (m.factorial:ℝ)

theorem gaussianTaylor (z : ℝ) :
    HasSum (fun m : ℕ => gaussianJet m * z^m / m.factorial) (exp (z^2)) := by
  have q := sparse 1 z 2 (by decide)
  rw [one_mul] at q
  apply q.congr_fun
  intro m
  unfold gaussianJet
  field_simp
  ring

theorem gaussianDiverges :
    ¬ Summable (fun j : ℕ => (V 3 (1/2) 0)^j / j.factorial * gaussianJet (2*j)) := by
  intro h
  apply example_diverges
  apply h.congr
  intro j
  have e := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2*j by omega)
  rw [show 2*j-j=j by omega, ← Nat.centralBinom_eq_two_mul_choose] at e
  simp only [gaussianJet,b,dvd_mul_right,if_true,Nat.mul_div_cancel_left _ (by decide : 0<2),
    one_pow,← e, Nat.cast_mul]
  field_simp
  ring

theorem gaussianGrouped :
    HasSum (fun m => stable (V 3 (1/2)) m * gaussianJet m)
      ((8*exp 1 + 12 + 6*exp 1 + exp 4)/27) := by
  rw [identify 3 (by norm_num) (by norm_num)]
  have H := grouped 3 (1/2) (fun z => exp ((z-u 3 (1/2))^2)) gaussianJet
    (fun k _ => gaussianTaylor _)
  convert H using 1
  norm_num [sum_range_succ,u,w,Nat.choose]
  ring
end
end Entry21
