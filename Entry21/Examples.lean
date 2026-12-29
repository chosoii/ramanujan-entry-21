import Entry21.Main
namespace Entry21
open Real Finset Filter Topology
noncomputable section

def rationalJet (m : ℕ) : ℝ :=
  (if 2 ∣ m then (-4:ℝ)^(m/2) else 0) * m.factorial

theorem rationalTaylor {z : ℝ} (hz : |z| < 1/2) :
    HasSum (fun m : ℕ => rationalJet m * z^m / m.factorial) (1/(1+4*z^2)) := by
  have hi : Function.Injective (fun j : ℕ => 2*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0<2) h
  have hu : |(-4:ℝ)*z^2| < 1 := by
    rw [abs_mul,abs_pow,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4),sq_abs]
    nlinarith [abs_lt.mp hz]
  apply (hi.hasSum_iff _).mp
  · rw [one_div,show 1+4*z^2 = 1 - -4*z^2 by ring]
    apply (hasSum_geometric_of_abs_lt_one hu).congr_fun
    intro m
    simp only [Function.comp_apply,rationalJet,dvd_mul_right,if_true,
      Nat.mul_div_cancel_left _ (by decide : 0<2),pow_mul,mul_pow]
    field_simp
    ring
  · intro m hm
    have hn : ¬ 2 ∣ m := fun ⟨k,h⟩ => hm ⟨k,h.symm⟩
    simp [rationalJet,hn]

theorem rationalValue :
    (∑ k ∈ range (3+1), w 3 (1/2) k * (1/(1+4*((k:ℝ)-1)^2))) = 421/765 := by
  norm_num [w,sum_range_succ,Nat.choose]

theorem rationalFailure :
    ¬ Summable (fun m => stable (V 3 (1/2)) m * rationalJet m) := by
  rw [identify 3 (by norm_num) (by norm_num)]
  intro s
  have t := s.tendsto_atTop_zero.comp
    (show Tendsto (fun j : ℕ => 2*j) atTop atTop from
      tendsto_atTop_mono (f := id) (fun j => show j ≤ 2*j by omega) tendsto_id)
  obtain ⟨j,hj⟩ := (t.abs.eventually (gt_mem_nhds
    (show |(0:ℝ)| < 1/2 by norm_num))).exists
  simp only [Function.comp_apply,h,rationalJet,dvd_mul_right,if_true,
    Nat.mul_div_cancel_left _ (by decide : 0<2)] at hj
  rw [div_mul_eq_mul_div, ← mul_assoc, mul_div_cancel_right₀ _ (by positivity),
    abs_mul,abs_pow,abs_neg,abs_of_pos (show (0:ℝ)<4 by norm_num)] at hj
  have e : (1/2:ℝ) ≤ moment 3 (1/2) (2*j) := by
    norm_num [moment,w,u,sum_range_succ,Nat.choose,pow_mul]
    linarith [show (0:ℝ) ≤ 0^j by positivity,show (1:ℝ) ≤ 4^j by exact one_le_pow₀ (by norm_num)]
  nlinarith [le_abs_self (moment 3 (1/2) (2*j)),show (1:ℝ) ≤ 4^j by exact one_le_pow₀ (by norm_num)]
end
end Entry21
