import Entry21.Weights
import Entry21.Notation

namespace Entry21
open Finset Polynomial
noncomputable section

/-- Coefficient of D^k in the factor with derivative order r+2. -/
def factorC (x : ℝ) (a : ℂ) (r k : ℕ) : ℂ :=
  if r+2 ∣ k then (a * L x (r+2))^(k/(r+2)) / (k/(r+2)).factorial else 0

/-- Successive products of the exponential factors, in derivative coordinates. -/
def stagesC (x : ℝ) (a : ℂ) : ℕ → ℕ → ℂ
  | 0, m => if 0 = m then 1 else 0
  | N+1, m => ∑ k ∈ range (m+1), factorC x a N k * stagesC x a N (m-k)

theorem factorNotation {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) (r j : ℕ) :
    factorC x a r ((r+2)*j) =
      (a * ((∑' k, Pterm x (r+1) k : ℝ) : ℂ) / (r+2).factorial)^j / j.factorial := by
  rw [factorC,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by omega),
    (pseries hx hx1 (r+1)).tsum_eq,Complex.ofReal_mul,Complex.ofReal_natCast,
    ← mul_assoc,mul_div_cancel_right₀ _ (by exact_mod_cast Nat.factorial_ne_zero (r+2))]

theorem stagesPoly (x : ℝ) (N m : ℕ) : PolyFn (fun a => stagesC x a N m) := by
  induction N generalizing m with
  | zero => simp only [stagesC]; exact pol_const _
  | succ N ih =>
    refine pol_sum (m+1) (fun k a => factorC x a N k * stagesC x a N (m-k)) ?_
    intro k _
    refine pol_mul ?_ (ih _)
    unfold factorC
    split
    · simp only [div_eq_mul_inv]
      exact pol_mul (pol_pow (pol_mul pol_id (pol_const _)) _) (pol_const _)
    · exact pol_const _

theorem stagesNat (x : ℝ) (n N m : ℕ) :
    stagesC x n N m = (stage (V n x) N m : ℂ) := by
  induction N generalizing m with
  | zero => simp [stagesC,stage,apply_ite Complex.ofReal]
  | succ N ih =>
    simp only [stagesC,stage,Complex.ofReal_sum,Complex.ofReal_mul,ih]
    apply sum_congr rfl
    intro k _
    simp [factorC,b,V,c,apply_ite Complex.ofReal]

theorem centerNat (x : ℝ) (n : ℕ) : center x n = (u n x : ℂ) := by
  simp [center,u]

theorem weightNat (x : ℝ) (n k : ℕ) : weight x n k = (w n x k : ℂ) := by
  simp [weight,rawNat,massNat,w,mul_comm]

theorem natMoment (x : ℝ) (n m : ℕ) :
    HasSum (fun k : ℕ => weight x n k * ((k:ℂ)-center x n)^m) (moment n x m : ℂ) := by
  unfold moment
  rw [Complex.ofReal_sum]
  have H := hasSum_sum_of_ne_finset_zero (s := range (n+1))
    (f := fun k : ℕ => weight x n k * ((k:ℂ)-center x n)^m) (by
      intro k hk
      simp [weightNat,w,Nat.choose_eq_zero_of_lt (show n < k by simpa using hk)])
  simpa only [weightNat,centerNat,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_sub,Complex.ofReal_natCast] using H

/-- Polynomial continuation in the exponent, never the identity theorem at infinity. -/
theorem complexMoment {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) (m N : ℕ)
    (hm : m ≤ N) :
    HasSum (fun k : ℕ => weight x a k * ((k:ℂ)-center x a)^m)
      (stagesC x a N m * m.factorial) := by
  obtain ⟨F,hF,sF⟩ := shiftedPowers hx hx1 m (fun t => 0 - center x t)
    (pol_sub (pol_const 0) (pol_center x))
  simp only [zero_sub, ← sub_eq_add_neg] at sF
  have e : ∀ n : ℕ, F n = stagesC x n N m * m.factorial := by
    intro n
    rw [(sF n).unique (natMoment x n m),stagesNat,fixed _ _ _ hm,identify n hx hx1,h,
      Complex.ofReal_div,Complex.ofReal_natCast,div_mul_cancel₀ _ (by exact_mod_cast Nat.factorial_ne_zero m)]
  rw [← onNat hF (pol_mul (stagesPoly x N m) (pol_const (m.factorial:ℂ))) e a]
  exact sF a

/-- Apply the product of N factors to an actual polynomial at z.
The factorial times a Taylor coefficient is the corresponding derivative. -/
def runPolynomial (x : ℝ) (a : ℂ) (N : ℕ) (P : ℂ[X]) (z : ℂ) :=
  ∑ m ∈ range (P.natDegree+1), stagesC x a N m * m.factorial * (taylor z P).coeff m

theorem complexPolynomial {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (a : ℂ) (P : ℂ[X]) (z : ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    HasSum (fun k : ℕ => weight x a k * P.eval (z+k-center x a))
      (runPolynomial x a N P z) := by
  apply (hasSum_sum (s := range (P.natDegree+1)) (fun m hm =>
    (complexMoment hx hx1 a m N ((Nat.le_of_lt_succ (mem_range.mp hm)).trans hN)).mul_right
      ((taylor z P).coeff m))).congr_fun
  intro k
  rw [← taylor_eval_sub z P,eval_eq_sum_range,natDegree_taylor,mul_sum]
  apply sum_congr rfl
  intro m _
  ring

theorem realParameter {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (a : ℝ) (P : ℂ[X]) (z : ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    HasSum (fun k : ℕ => weight x a k * P.eval (z+k-center x a))
      (runPolynomial x a N P z) :=
  complexPolynomial hx hx1 a P z N hN

theorem finitePolynomial {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (n : ℕ) (P : ℂ[X]) (z : ℂ) (N : ℕ) (hN : P.natDegree ≤ N) :
    runPolynomial x n N P z =
      ∑ k ∈ range (n+1), (w n x k : ℂ) * P.eval (z+k-u n x) := by
  rw [← (complexPolynomial hx hx1 n P z N hN).tsum_eq,tsum_eq_sum (s := range (n+1))]
  · simp only [weightNat,centerNat]
  · intro k hk
    simp [weightNat,w,Nat.choose_eq_zero_of_lt (show n < k by simpa using hk)]

end
end Entry21
