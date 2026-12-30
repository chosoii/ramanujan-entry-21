import Entry21.Extension
import Mathlib.Analysis.Calculus.SmoothSeries

namespace Entry21
open Set Finset
noncomputable section

theorem rawScale (x : ℝ) (a : ℂ) (k : ℕ) :
    raw x a k = raw 1 a k * (x:ℂ)^k := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [raw,ih,raw,pow_succ,Complex.ofReal_one]
    ring

theorem massZero (a : ℂ) : mass 0 a = 1 := by
  unfold mass
  rw [tsum_eq_single 0]
  · rfl
  · intro k hk
    simp [rawScale 0 a k,zero_pow hk]

def dRaw (a : ℂ) : ℕ → ℝ → ℂ
  | 0, _ => 0
  | k+1, y => a * raw y (a-1) k

theorem rawDeriv (a : ℂ) (k : ℕ) (y : ℝ) :
    HasDerivAt (fun t : ℝ => raw t a k) (dRaw a k y) y := by
  cases k with
  | zero => exact hasDerivAt_const _ _
  | succ k =>
    rw [show (fun t : ℝ => raw t a (k+1)) = (fun t : ℝ => raw 1 a (k+1) * (t:ℂ)^(k+1)) from funext (fun t => rawScale t a (k+1))]
    have H := (((hasDerivAt_id' (y:ℂ)).pow (k+1)).const_mul (raw 1 a (k+1))).comp_ofReal
    convert H using 1
    rw [dRaw,rawScale y (a-1),Nat.cast_succ,Nat.add_sub_cancel]
    have e := rawStep 1 a k
    rw [Complex.ofReal_one,mul_one] at e
    linear_combination -(y:ℂ)^k * e

theorem massDeriv {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (a : ℂ) :
    HasDerivAt (fun t => mass t a) (a * mass x (a-1)) x := by
  let r := (x+1)/2
  have hr : 0 < r := by unfold r; linarith
  have hr1 : r < 1 := by unfold r; linarith
  have H : Summable (fun k => dRaw a k r) := by
    rw [← summable_nat_add_iff 1]
    exact (rawSummable hr hr1 (a-1)).mul_left a
  have h0 : Summable (raw 0 a) := by
    rw [← summable_nat_add_iff 1]
    simp [raw]; exact summable_zero
  have B : ∀ k, ∀ t ∈ Ioo (-r) r, ‖dRaw a k t‖ ≤ ‖dRaw a k r‖ := by
    intro k t ht
    cases k with
    | zero => simp [dRaw]
    | succ k =>
      rw [dRaw,dRaw,rawScale t,rawScale r]
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr]
      gcongr
      exact (abs_lt.mpr ht).le
  have D := hasDerivAt_tsum_of_isPreconnected (g := fun k t => raw t a k)
    (g' := dRaw a) H.norm isOpen_Ioo isPreconnected_Ioo
    (fun k t _ => rawDeriv a k t) B (show (0:ℝ) ∈ Ioo (-r) r from ⟨by linarith,hr⟩)
    h0 (show x ∈ Ioo (-r) r from ⟨by linarith,by unfold r; linarith⟩)
  have S : Summable (raw x (a-1)) := by
    rcases hx.eq_or_lt with e|h
    · subst x
      rw [← summable_nat_add_iff 1]
      simp [raw]; exact summable_zero
    · exact rawSummable h hx1 _
  have J : HasSum (fun k => dRaw a k x) (a * mass x (a-1)) := by
    apply (hasSum_nat_add_iff' 1).mp
    rw [sum_range_one,dRaw,sub_zero]
    exact S.hasSum.mul_left a
  rw [J.tsum_eq] at D
  exact D

theorem complexBinomial {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) :
    mass x a = Complex.exp (a * Real.log (1+x)) := by
  let f := fun t : ℝ => mass t a * Complex.exp (-(a * Real.log (1+t)))
  have hf : ∀ t ∈ Icc 0 x, HasDerivAt f 0 t := by
    intro t ht
    have ht1 := lt_of_le_of_lt ht.2 hx1
    have ht0 := ht.1
    have E : mass t a = mass t (a-1) * (1+(t:ℂ)) := by
      rcases ht0.eq_or_lt with e|h
      · subst t; simp [massZero]
      · have e := massAdd h ht1 (a-1) (↑(1:ℕ))
        rw [massNat,Nat.cast_one,sub_add_cancel,pow_one] at e
        exact e
    have d : 1+t ≠ 0 := by linarith
    have dc : 1+(t:ℂ) ≠ 0 := by exact_mod_cast d
    have L := (((hasDerivAt_id' t).const_add 1).log d).ofReal_comp
    convert (massDeriv ht0 ht1 a).mul ((L.const_mul a).neg.cexp) using 1
    rw [E,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_add,Complex.ofReal_one]
    field_simp
    ring
  have H := (convex_Icc (0:ℝ) x).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℝ) (f := f) (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => by
      rw [DifferentiableAt.fderivWithin (hf t ht).differentiableAt (uniqueDiffOn_Icc hx t ht), (hf t ht).hasFDerivAt.fderiv]
      ext; simp)
    (right_mem_Icc.mpr hx.le) (left_mem_Icc.mpr hx.le)
  change mass x a * _ = mass 0 a * _ at H
  simp only [massZero,add_zero,Real.log_one,Complex.ofReal_zero,mul_zero,neg_zero,
    Complex.exp_zero,one_mul,Complex.exp_neg,← div_eq_mul_inv] at H
  exact (div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp H

theorem entry21Complex {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (a : ℂ) (P : Polynomial ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    HasSum (fun k : ℕ => raw x a k * P.eval (k:ℂ))
      (Complex.exp (a * Real.log (1+x)) * runPolynomial x a N P (center x a)) := by
  rw [← complexBinomial hx hx1]
  apply ((complexPolynomial hx hx1 a P (center x a) N hN).mul_left (mass x a)).congr_fun
  intro k
  rw [add_comm,add_sub_cancel_right,weight,← mul_assoc,mul_div_cancel₀ _ (massNe hx hx1 a)]
end
end Entry21
