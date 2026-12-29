import Entry21.Test
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
namespace Entry21
open Real Finset Filter Topology
noncomputable section

def b (d : ℝ) (r k : ℕ) :=
  if r ∣ k then d^(k/r)/((k/r).factorial:ℝ) else 0

def stage (v : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, m => if 0 = m then 1 else 0
  | N+1, m => ∑ k ∈ range (m+1), b (v N) (N+2) k * stage v N (m-k)

def stable (v : ℕ → ℝ) (m : ℕ) := stage v m m

theorem sparse (d a : ℝ) (r : ℕ) (hr : 0 < r) :
    HasSum (fun k => b d r k * a^k) (exp (d*a^r)) := by
  have hi : Function.Injective (fun j : ℕ => r*j) := fun _ _ h => Nat.eq_of_mul_eq_mul_left hr h
  apply (hi.hasSum_iff _).mp
  · apply (exponential (d*a^r)).congr_fun
    intro j
    simp [Function.comp, b, Nat.mul_div_cancel_left _ hr, pow_mul, mul_pow]
    ring
  · intro k hk
    have hn : ¬ r ∣ k := fun ⟨l,hl⟩ => hk ⟨l,hl.symm⟩
    simp [b, hn]

theorem evalStage (v : ℕ → ℝ) (N : ℕ) (a : ℝ) :
    HasSum (fun m => stage v N m * a^m)
      (∏ r ∈ range N, exp (v r*a^(r+2))) := by
  induction N with
  | zero =>
    simp only [stage, prod_range_zero]
    apply (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun
    intro m
    by_cases h : m = 0
    · simp [h]
    · simp [h, Ne.symm h]
  | succ N ih =>
    have H := sparse (v N) a (N+2) (by omega)
    have H' := hasSum_sum_range_mul_of_summable_norm (f := fun k => b (v N) (N+2) k * a^k) (g := fun k => stage v N k * a^k) (by simpa only [Real.norm_eq_abs] using H.summable.abs) (by simpa only [Real.norm_eq_abs] using ih.summable.abs)
    rw [H.tsum_eq, ih.tsum_eq, mul_comm] at H'
    rw [prod_range_succ]
    apply H'.congr_fun
    intro m
    rw [stage, sum_mul]
    apply sum_congr rfl
    intro k hk
    have hh := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))
    calc
      _ = b (v N) (N+2) k * stage v N (m-k) * a^(k+(m-k)) := by rw [hh]
      _ = _ := by rw [pow_add]; ring

theorem fixed (v : ℕ → ℝ) (m N : ℕ) (hm : m ≤ N) :
    stage v N m = stable v m := by
  induction N, hm using Nat.le_induction with
  | base => rfl
  | succ N hn ih =>
    rw [stage, sum_eq_single 0]
    · simpa [b] using ih
    · intro k hk hk0
      have ht : ¬ (N+2) ∣ k := fun h => by
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) h
        have := mem_range.mp hk
        omega
      simp [b,ht]
    · simp

theorem posStage (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i) (N m : ℕ) :
    0 ≤ stage v N m := by
  induction N generalizing m with
  | zero => simp [stage]; split <;> norm_num
  | succ N ih =>
    rw [stage]
    apply sum_nonneg
    intro k _
    exact mul_nonneg (by unfold b; split; exact div_nonneg (pow_nonneg (hv _) _) (by positivity); exact le_rfl) (ih _)

theorem dominate (v : ℕ → ℝ) (N m : ℕ) :
    |stage v N m| ≤ stable (fun i => |v i|) m := by
  let w := fun i => |v i|
  have hp := posStage w (fun _ => abs_nonneg _)
  have base : |stage v N m| ≤ stage w N m := by
    induction N generalizing m with
    | zero => rw [stage,stage]; split <;> norm_num
    | succ N ih =>
      rw [stage,stage]
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro k _
      rw [abs_mul]
      have e : |b (v N) (N+2) k| = b (w N) (N+2) k := by
        unfold b w
        split <;> simp [abs_div,abs_pow]
      rw [e]
      exact mul_le_mul_of_nonneg_left (ih _) (e ▸ abs_nonneg _)
  have mono : Monotone (fun j => stage w j m) := by
    apply monotone_nat_of_le_succ
    intro j
    change stage w j m ≤ stage w (j+1) m
    rw [stage]
    have h := single_le_sum (f := fun k => b (w j) (j+2) k * stage w j (m-k))
      (fun k _ => mul_nonneg (by unfold b w; split <;> positivity) (hp _ _))
      (show 0 ∈ range (m+1) by simp)
    simpa [b] using h
  exact base.trans ((mono (le_max_left N m)).trans_eq (fixed w m _ (le_max_right N m)))
end
end Entry21
