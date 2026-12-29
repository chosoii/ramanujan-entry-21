import Entry21.Radius
namespace Entry21
open Real Finset Filter Topology
noncomputable section

def act (v : ℕ → ℝ) (N : ℕ) (J : ℕ → ℝ) :=
  ∑' m, stage v N m * J m

theorem start (v J : ℕ → ℝ) : act v 0 J = J 0 := by
  unfold act
  rw [tsum_eq_single 0]
  · simp [stage]
  · intro m hm
    simp [stage,Ne.symm hm]

theorem diagonal {f : ℕ × ℕ → ℝ} (hf : Summable f) :
    (∑' p, f p) = ∑' m, ∑ k ∈ range (m+1), f (k,m-k) := by
  simp_rw [← Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => f (k,l))]
  conv_rhs => congr; ext; rw [← Finset.sum_finset_coe, ← tsum_fintype]
  rw [← sigmaAntidiagonalEquivProd.tsum_eq f]
  exact ((sigmaAntidiagonalEquivProd.summable_iff.mpr hf)).tsum_sigma'
    (fun n => (hasSum_fintype _).summable)

theorem written (v J : ℕ → ℝ) (N : ℕ) {C B : ℝ} (hb : 0 ≤ B)
    (hJ : ∀ m, |J m| ≤ C*B^m) :
    HasSum (fun j : ℕ => (v N)^j / j.factorial *
      act v N (fun m => J ((N+2)*j+m))) (act v (N+1) J) := by
  let f := fun p : ℕ × ℕ => b (v N) (N+2) p.1 * stage v N p.2 * J (p.1+p.2)
  have sf : Summable f := by
    have h := summable_mul_of_summable_norm
      (f := fun k => b (v N) (N+2) k * B^k) (g := fun k => stage v N k * B^k)
      (by simpa only [Real.norm_eq_abs] using (sparse (v N) B (N+2) (by omega)).summable.abs)
      (by simpa only [Real.norm_eq_abs] using (evalStage v N B).summable.abs)
    apply summable_abs_iff.mp
    apply Summable.of_nonneg_of_le (fun _ => abs_nonneg _) _ (h.abs.mul_left C)
    intro p
    unfold f
    simp only [abs_mul,abs_pow,abs_of_nonneg hb]
    apply (mul_le_mul_of_nonneg_left (hJ (p.1+p.2)) (by positivity)).trans_eq
    rw [pow_add]
    ring
  have e : (∑' p, f p) = act v (N+1) J := by
    rw [diagonal sf,act]
    apply tsum_congr
    intro m
    rw [stage,sum_mul]
    apply sum_congr rfl
    intro k hk
    simp only [f,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hk))]
  have hf := sf.hasSum.prod_fiberwise (fun k => (sf.prod_factor k).hasSum)
  rw [e] at hf
  have hi : Function.Injective (fun j : ℕ => (N+2)*j) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left (by omega : 0 < N+2) h
  have z : ∀ k ∉ Set.range (fun j => (N+2)*j), (∑' l, f (k,l)) = 0 := by
    intro k hk
    have hn : ¬ (N+2) ∣ k := fun ⟨l,hl⟩ => hk ⟨l,hl.symm⟩
    simp [f,b,hn]
  apply ((hi.hasSum_iff z).mpr hf).congr_fun
  intro j
  simp only [act,← tsum_mul_left,Function.comp_apply,f,b,dvd_mul_right,if_true,
    Nat.mul_div_cancel_left _ (by omega : 0<N+2),mul_assoc]
end
end Entry21
