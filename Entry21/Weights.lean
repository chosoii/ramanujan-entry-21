import Entry21.Main
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Vandermonde

namespace Entry21
open Polynomial Finset Filter Topology
noncomputable section

def PolyFn (f : ℂ → ℂ) := ∃ p : ℂ[X], ∀ a, p.eval a = f a

theorem pol_const (c : ℂ) : PolyFn (fun _ => c) :=
  ⟨C c, by simp⟩

theorem pol_id : PolyFn (fun a => a) := ⟨X, by simp⟩

variable {f g : ℂ → ℂ}

theorem pol_mul (h : PolyFn f) (j : PolyFn g) : PolyFn (fun a => f a * g a) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  exact ⟨p*q, by simp [hp,hq]⟩

theorem pol_sub (h : PolyFn f) (j : PolyFn g) : PolyFn (fun a => f a - g a) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  exact ⟨p-q, by simp [hp,hq]⟩

theorem pol_pow (h : PolyFn f) (k : ℕ) : PolyFn (fun a => f a ^ k) := by
  obtain ⟨p,hp⟩ := h
  exact ⟨p^k, by simp [hp]⟩

theorem pol_comp (h : PolyFn f) (j : PolyFn g) : PolyFn (fun a => f (g a)) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  exact ⟨p.comp q, by simp [eval_comp,hp,hq]⟩

theorem pol_sum (N : ℕ) (F : ℕ → ℂ → ℂ) (h : ∀ i, i < N → PolyFn (F i)) :
    PolyFn (fun a => ∑ i ∈ range N, F i a) := by
  induction N with
  | zero => simpa using pol_const 0
  | succ N ih =>
    obtain ⟨p,hp⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨q,hq⟩ := h N (by omega)
    exact ⟨p+q, by simp [sum_range_succ,hp,hq]⟩

theorem onNat (h : PolyFn f) (j : PolyFn g) (e : ∀ n : ℕ, f n = g n) (a : ℂ) :
    f a = g a := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  have l : p = q := eq_of_infinite_eval_eq p q
    ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono (by
      rintro _ ⟨n,rfl⟩
      exact (hp n).trans ((e n).trans (hq n).symm)))
  rw [← hp, ← hq, l]

/-- Unnormalized generalized binomial weights, by the adjacent-term ratio. -/
def raw (x : ℝ) (a : ℂ) : ℕ → ℂ
  | 0 => 1
  | k+1 => raw x a k * (a - k) * x / ((k:ℂ)+1)

theorem rawPoly (x : ℝ) (k : ℕ) : PolyFn (fun a => raw x a k) := by
  induction k with
  | zero => exact pol_const 1
  | succ k ih =>
    simp only [raw,div_eq_mul_inv]
    exact pol_mul (pol_mul (pol_mul ih (pol_sub pol_id (pol_const _))) (pol_const _)) (pol_const _)

theorem rawNat (x : ℝ) (n k : ℕ) :
    raw x n k = (n.choose k : ℂ) * (x:ℂ)^k := by
  induction k with
  | zero => simp [raw]
  | succ k ih =>
    rw [raw,ih,pow_succ]
    have h : (n.choose (k+1) : ℂ) * (k+1) = (n.choose k : ℂ) * (n-k) := by
      by_cases e : k ≤ n
      · exact_mod_cast (show (n.choose (k+1) : ℂ) * (k+1) = (n.choose k : ℂ) * (n-k) by
          rw [← Nat.cast_sub e]; exact_mod_cast Nat.choose_succ_right_eq n k)
      · simp [Nat.choose_eq_zero_of_lt (show n < k by omega),
          Nat.choose_eq_zero_of_lt (show n < k+1 by omega)]
    have d : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    apply (div_eq_iff d).mpr
    linear_combination -(x:ℂ)^(k+1) * h

theorem rawConv (x : ℝ) (a b : ℂ) (m : ℕ) :
    raw x (a+b) m = ∑ k ∈ range (m+1), raw x a k * raw x b (m-k) := by
  have addc (c : ℂ) : PolyFn (fun t => t + c) := ⟨X+C c, by simp⟩
  refine onNat (pol_comp (rawPoly x m) (addc b))
    (pol_sum _ (fun k t => raw x t k * raw x b (m-k))
      (fun k _ => pol_mul (rawPoly x k) (pol_const _))) ?_ a
  intro n
  have cn : PolyFn (fun t : ℂ => n + t) := by
    convert addc (n:ℂ) using 1
    ext t
    all_goals simp [add_comm]
  refine onNat (pol_comp (rawPoly x m) cn)
    (pol_sum _ (fun k t => raw x n k * raw x t (m-k))
      (fun k _ => pol_mul (pol_const _) (rawPoly x _))) ?_ b
  intro l
  change raw x ((n:ℂ)+l) m = _
  rw [← Nat.cast_add, rawNat, Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => n.choose i * l.choose j), Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro k hk
  dsimp only
  rw [rawNat, rawNat, Nat.cast_mul]
  have e : (x:ℂ)^k * (x:ℂ)^(m-k) = (x:ℂ)^m := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  rw [← e]
  ring

theorem rawSummable {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) :
    Summable (raw x a) := by
  apply summable_of_ratio_norm_eventually_le (show (x+1)/2 < 1 by linarith)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (‖a‖ * x))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < (1-x)/2 by linarith))] with k hk
  rw [raw, norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hx, ← Nat.cast_one (R := ℂ), ← Nat.cast_add, Complex.norm_natCast,
    Nat.cast_add, Nat.cast_one]
  have dk : 0 < (k:ℝ)+1 := by positivity
  have h := norm_sub_le a (k:ℂ)
  rw [Complex.norm_natCast] at h
  change ‖a‖ * x * (1 / ((k:ℝ)+1)) < _ at hk
  rw [← mul_div_assoc, mul_one, div_lt_iff₀ dk] at hk
  rw [div_le_iff₀ dk]
  calc
    _ ≤ ‖raw x a k‖ * ((x+1)/2 * (k+1)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right h hx.le]
    _ = _ := by ring

def mass (x : ℝ) (a : ℂ) := ∑' k, raw x a k

theorem massNat (x : ℝ) (n : ℕ) : mass x n = (1+(x:ℂ))^n := by
  unfold mass
  rw [tsum_eq_sum (s := range (n+1)), add_comm (1:ℂ), add_pow]
  · apply sum_congr rfl
    intros
    rw [rawNat,one_pow]
    ring
  · intro k hk
    rw [rawNat,Nat.choose_eq_zero_of_lt (by simpa using hk),Nat.cast_zero,zero_mul]

theorem massAdd {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a b : ℂ) :
    mass x (a+b) = mass x a * mass x b := by
  exact ((hasSum_sum_range_mul_of_summable_norm (rawSummable hx hx1 a).norm
    (rawSummable hx hx1 b).norm).congr_fun (fun m => rawConv x a b m)).tsum_eq

theorem massNe {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) : mass x a ≠ 0 := by
  have e := massAdd hx hx1 a (-a)
  rw [add_neg_cancel, ← Nat.cast_zero (R := ℂ), massNat, pow_zero] at e
  intro h
  simp [h] at e

def weight (x : ℝ) (a : ℂ) (k : ℕ) := raw x a k / mass x a
def center (x : ℝ) (a : ℂ) := a * x / (1+(x:ℂ))

theorem total {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) :
    HasSum (weight x a) 1 := by
  have h := (rawSummable hx hx1 a).hasSum.div_const (mass x a)
  rw [show (∑' k, raw x a k) = mass x a from rfl,div_self (massNe hx hx1 a)] at h
  exact h

theorem rawStep (x : ℝ) (a : ℂ) (k : ℕ) :
    raw x a (k+1) * ((k:ℂ)+1) = a * x * raw x (a-1) k := by
  have d (j : ℕ) : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  induction k with
  | zero => simp [raw, mul_comm]
  | succ k ih =>
    rw [raw, div_mul_cancel₀ _ (d _), show raw x (a-1) (k+1) = raw x (a-1) k * (a-1-k) * x / ((k:ℂ)+1) from rfl, Nat.cast_succ]
    rw [← mul_div_assoc, eq_div_iff (d k)]
    linear_combination (a - k - 1) * (x:ℂ) * ih

theorem weightStep {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (a : ℂ) (k : ℕ) :
    weight x a (k+1) * ((k:ℂ)+1) = center x a * weight x (a-1) k := by
  have e := massAdd hx hx1 (a-1) (↑(1:ℕ))
  rw [massNat, Nat.cast_one, sub_add_cancel,pow_one] at e
  unfold weight center
  rw [div_mul_eq_mul_div,rawStep,e]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem pol_add (h : PolyFn f) (j : PolyFn g) : PolyFn (fun a => f a + g a) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := j
  exact ⟨p+q, by simp only [eval_add,hp,hq,forall_const]⟩

theorem pol_center (x : ℝ) : PolyFn (center x) := by
  unfold center
  simp only [div_eq_mul_inv]
  exact pol_mul (pol_mul pol_id (pol_const _)) (pol_const _)

/-- The size-bias shift works algebraically even for complex weights. -/
theorem shiftedPowers {x : ℝ} (hx : 0 < x) (hx1 : x < 1) (m : ℕ)
    (z : ℂ → ℂ) (hz : PolyFn z) :
    ∃ F : ℂ → ℂ, PolyFn F ∧ ∀ a : ℂ,
      HasSum (fun k : ℕ => weight x a k * ((k:ℂ) + z a)^m) (F a) := by
  induction m generalizing z with
  | zero =>
    refine ⟨_,pol_const 1,fun a => ?_⟩
    simpa using total hx hx1 a
  | succ m ih =>
    obtain ⟨F,hF,sF⟩ := ih z hz
    obtain ⟨G,hG,sG⟩ := ih (fun b => z (b+1)+1)
      (pol_add (pol_comp hz (pol_add pol_id (pol_const 1))) (pol_const 1))
    refine ⟨_,pol_add (pol_mul (pol_center x) (pol_comp hG (pol_sub pol_id (pol_const 1))))
      (pol_mul hz hF),fun a => ?_⟩
    have H : HasSum (fun k : ℕ => weight x a k * k * ((k:ℂ)+z a)^m)
        (center x a * G (a-1)) := by
      apply (hasSum_nat_add_iff' 1).mp
      simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_mul,sub_zero]
      apply ((sG (a-1)).mul_left (center x a)).congr_fun
      intro k
      rw [Nat.cast_add,Nat.cast_one,weightStep hx hx1,sub_add_cancel]
      ring
    apply (H.add ((sF a).mul_left (z a))).congr_fun
    intro k
    rw [pow_succ]
    ring
end
end Entry21
