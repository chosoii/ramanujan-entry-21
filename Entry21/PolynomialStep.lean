import Entry21.Extension
import Entry21.ComplexStage

namespace Entry21
open Polynomial Finset
noncomputable section

/-- The intermediate polynomial after N factors, before evaluation. -/
def polynomialStage (x : ℝ) (a : ℂ) (P : ℂ[X]) (N : ℕ) : ℂ[X] :=
  ∑ m ∈ range (P.natDegree+1), C (stagesC x a N m) * derivative^[m] P

theorem polynomialStart (x : ℝ) (a : ℂ) (P : ℂ[X]) :
    polynomialStage x a P 0 = P := by
  unfold polynomialStage
  rw [sum_eq_single 0]
  · simp [stagesC]
  · intro m _ hm
    simp [stagesC,Ne.symm hm]
  · simp

theorem polynomialEval (x : ℝ) (a : ℂ) (P : ℂ[X]) (N : ℕ) (z : ℂ) :
    (polynomialStage x a P N).eval z = runPolynomial x a N P z := by
  rw [polynomialStage,eval_finset_sum,runPolynomial]
  apply sum_congr rfl
  intro m _
  rw [eval_mul,eval_C,taylor_coeff,← factorial_smul_hasseDeriv,
    LinearMap.smul_apply,nsmul_eq_mul,eval_mul,eval_natCast,mul_assoc]

theorem polynomialDerivatives (x : ℝ) (a : ℂ) (P : ℂ[X]) (N k : ℕ) (z : ℂ) :
    (derivative^[k] (polynomialStage x a P N)).eval z =
      ∑' m : ℕ, stagesC x a N m * (derivative^[k+m] P).eval z := by
  rw [polynomialStage,iterate_derivative_sum,eval_finset_sum,
    tsum_eq_sum (s := range (P.natDegree+1))]
  · apply sum_congr rfl
    intro m _
    rw [iterate_derivative_C_mul,eval_mul,eval_C,Function.iterate_add_apply]
  · intro m hm
    rw [mem_range] at hm
    rw [iterate_derivative_eq_zero (show P.natDegree < k+m by omega),eval_zero,mul_zero]

/-- Equation (1) for a complex exponent. The function differentiated on the
right is precisely the preceding polynomial, including at the first step. -/
theorem polynomialStep {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (a : ℂ) (P : ℂ[X]) (N : ℕ) (z : ℂ) :
    HasSum (fun j : ℕ =>
      (a * ((∑' l, Pterm x (N+1) l : ℝ) : ℂ) / (N+2).factorial)^j / j.factorial *
        (derivative^[(N+2)*j] (polynomialStage x a P N)).eval z)
      ((polynomialStage x a P (N+1)).eval z) := by
  let f := fun p : ℕ × ℕ => factorC x a N p.1 *
    (stagesC x a N p.2 * (derivative^[p.1+p.2] P).eval z)
  have sf : Summable f := by
    apply HasSum.summable
      (hasSum_sum_of_ne_finset_zero (s := (range (P.natDegree+1)) ×ˢ
        (range (P.natDegree+1))) (f := f) ?_)
    rintro ⟨i,j⟩ h
    simp only [mem_product,mem_range] at h
    dsimp only [f]
    rw [iterate_derivative_eq_zero (show P.natDegree < i+j by omega)]
    simp
  have e : (∑' p, f p) = (polynomialStage x a P (N+1)).eval z := by
    rw [diagonalC sf, ← Function.iterate_zero_apply derivative (polynomialStage x a P (N+1)),
      polynomialDerivatives]
    apply tsum_congr
    intro m
    rw [stagesC,sum_mul,zero_add]
    apply sum_congr rfl
    intro i hi
    simp only [f,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi)),mul_assoc]
  have hf := sf.hasSum.prod_fiberwise (fun k => (sf.prod_factor k).hasSum)
  rw [e] at hf
  have hi : Function.Injective (fun j : ℕ => (N+2)*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < N+2) h
  have zero : ∀ k ∉ Set.range (fun j => (N+2)*j), (∑' l, f (k,l)) = 0 := by
    intro k hk
    have hn : ¬ (N+2) ∣ k := fun ⟨l,hl⟩ => hk ⟨l,hl.symm⟩
    simp [f,factorC,hn]
  apply ((hi.hasSum_iff zero).mpr hf).congr_fun
  intro j
  rw [polynomialDerivatives,← tsum_mul_left]
  simp only [Function.comp_apply,f,factorNotation hx hx1]

theorem polynomialAverage {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (a : ℂ) (P : ℂ[X]) (z : ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    HasSum (fun k : ℕ => weight x a k * P.eval (z+k-center x a))
      ((polynomialStage x a P N).eval z) := by
  rw [polynomialEval]
  exact complexPolynomial hx hx1 a P z N hN
end
end Entry21
