import HilbertSchurTest
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertBoundedDiagonal
open HilbertSchurTest
set_option maxHeartbeats 1000000

theorem mem_square {f : ℕ→ℝ} (h : Summable (fun j => (f j)^2)) : Memℓp f 2 := by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).2
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

theorem norm_sq (x : Seq) : ‖x‖^2=∑' i, (x i)^2 := by
  have H := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x).tsum_eq
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using H.symm

theorem diag_square (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j, |d j|≤C) (x : Seq) :
    Summable (fun j => (d j*x j)^2) := by
  have H := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x).summable
  have HS : Summable (fun j : ℕ => (x j)^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using H
  apply Summable.of_nonneg_of_le (fun _=>sq_nonneg _) _ (HS.mul_left (C^2))
  intro j
  rw [mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have HH := pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
  simpa only [sq_abs] using HH

noncomputable def diagAct (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j, |d j|≤C) (x : Seq) : Seq :=
  ⟨fun j => d j*x j,mem_square (diag_square d C hC hd x)⟩

theorem diagAct_bound (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j, |d j|≤C) (x : Seq) :
    ‖diagAct d C hC hd x‖≤C*‖x‖ := by
  have H : ‖diagAct d C hC hd x‖^2≤C^2*‖x‖^2 := by
    rw [norm_sq,norm_sq,← tsum_mul_left]
    have HS : Summable (fun j : ℕ => (x j)^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
        (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x).summable
    apply (diag_square d C hC hd x).tsum_le_tsum _ (HS.mul_left _)
    intro j
    change (d j*x j)^2≤C^2*(x j)^2
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd j) 2
  nlinarith [norm_nonneg (diagAct d C hC hd x),mul_nonneg hC (norm_nonneg x)]

noncomputable def diagOp (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j, |d j|≤C) : Seq→L[ℝ] Seq :=
  ({toFun := diagAct d C hC hd
    map_add' := by
      intro x y; apply lp.ext; funext j; change d j*(x j+y j)=d j*x j+d j*y j;ring
    map_smul' := by
      intro c x; apply lp.ext; funext j;change d j*(c*x j)=c*(d j*x j);ring} : Seq→ₗ[ℝ] Seq).mkContinuous
      C (diagAct_bound d C hC hd)

theorem diagOp_apply (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j, |d j|≤C) (x : Seq) (i : ℕ) :
    diagOp d C hC hd x i=d i*x i := rfl

theorem diagOp_single (d : ℕ→ℝ) (C : ℝ) (hC : 0≤C) (hd : ∀ j, |d j|≤C) (j : ℕ) :
    diagOp d C hC hd (lp.single 2 j (1:ℝ))=d j • lp.single 2 j (1:ℝ) := by
  apply lp.ext
  funext i
  rw [diagOp_apply]
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.single_apply]
  by_cases h : i=j
  · subst i; simp
  · simp [Pi.single_apply,h]


#print axioms diagAct_bound
#print axioms diagOp_single
end HilbertBoundedDiagonal
