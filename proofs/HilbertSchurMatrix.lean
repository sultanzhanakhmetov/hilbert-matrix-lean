import HilbertSchurTest
import Mathlib.Analysis.InnerProductSpace.l2Space
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSchurMatrix
open HilbertSchurTest
set_option maxHeartbeats 1000000

variable (A : ℕ→ℕ→ℝ) (w : ℕ→ℝ) (M : ℝ)
variable (hM : 0≤M) (hw : ∀ j,0<w j)
variable (hrow : ∀ i:ℕ,∀ S:Finset ℕ, (∑ j∈S,|A i j| *(w j/w i))≤M)
variable (hcol : ∀ j:ℕ,∀ S:Finset ℕ, (∑ i∈S,|A i j| *(w i/w j))≤M)

theorem row_square_sum (i : ℕ) (hM : 0≤M) (hw : ∀ j,0<w j)
    (hrow : ∀ i:ℕ,∀ S:Finset ℕ, (∑ j∈S,|A i j| *(w j/w i))≤M)
    (hcol : ∀ j:ℕ,∀ S:Finset ℕ, (∑ i∈S,|A i j| *(w i/w j))≤M) :
    Summable (fun j=>(A i j)^2) := by
  have hpoint (j:ℕ) : |A i j| *(w i/w j)≤M := by simpa using hcol j {i}
  apply summable_of_sum_range_le (fun _=>sq_nonneg _) (c:=M^2)
  intro n
  calc
    _ = ∑ j∈range n,(|A i j| *(w j/w i))*(|A i j| *(w i/w j)) := by
      apply sum_congr rfl
      intro j hj
      field_simp [(hw i).ne',(hw j).ne']
      rw [sq_abs]
    _ ≤ ∑ j∈range n,(|A i j| *(w j/w i))*M := sum_le_sum (fun j _=>mul_le_mul_of_nonneg_left (hpoint j) (by have := hw i;have := hw j;positivity))
    _ ≤ M^2 := by rw [← sum_mul]; exact (mul_le_mul_of_nonneg_right (hrow i _) hM).trans_eq (by ring)

theorem mem_square {f : ℕ→ℝ} (h : Summable (fun j => (f j)^2)) : Memℓp f 2 := by
  apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).2
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

noncomputable def row (i : ℕ) : Seq := ⟨A i,mem_square (row_square_sum A w M i hM hw hrow hcol)⟩

include hM hw hrow hcol

theorem finite_bound (x : Seq) (S T : Finset ℕ) :
    (∑ i∈S,(∑ j∈T,A i j*x j)^2)≤M^2*‖x‖^2 := by
  have Hsquare (i : ℕ) : (∑ j∈T,A i j*x j)^2≤M*∑ j∈T,|A i j| *(w i/w j)*(x j)^2 := by
    apply (row_cauchy _ _ w (w i) T (hw i) hw).trans
    exact mul_le_mul_of_nonneg_right (hrow i _) (sum_nonneg (fun j _=>by have := hw i; have := hw j; positivity))
  calc
    _ ≤ ∑ i∈S,M*∑ j∈T,|A i j| *(w i/w j)*(x j)^2 := sum_le_sum (fun i _=>Hsquare i)
    _ = M*∑ j∈T,(∑ i∈S,|A i j| *(w i/w j))*(x j)^2 := by rw [← mul_sum,sum_comm]; simp_rw [sum_mul]
    _ ≤ M*∑ j∈T,M*(x j)^2 := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hcol j _) (sq_nonneg _))) hM
    _ = M^2*∑ j∈T,(x j)^2 := by rw [← mul_sum];ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      have Hx := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x)
      have HH : HasSum (fun j : ℕ => (x j)^2) (‖x‖^2) := by
        simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using Hx
      rw [← HH.tsum_eq]
      exact HH.summable.sum_le_tsum _ (fun j hj=>sq_nonneg _)

theorem row_limit (x : Seq) (i : ℕ) :
    Tendsto (fun n : ℕ=>∑ j∈range n,A i j*x j) atTop (𝓝 ⟪row A w M hM hw hrow hcol i,x⟫_ℝ) := by
  have H := (lp.hasSum_single (by norm_num : (2:ℝ≥0∞)≠⊤) x).tendsto_sum_nat
  have J : Tendsto (fun n:ℕ=>⟪row A w M hM hw hrow hcol i,∑ j∈range n,lp.single 2 j (x j)⟫_ℝ) atTop (𝓝 ⟪row A w M hM hw hrow hcol i,x⟫_ℝ) :=
    (tendsto_const_nhds (x:=row A w M hM hw hrow hcol i)).inner H
  apply J.congr'
  filter_upwards with n
  rw [inner_sum]
  apply sum_congr rfl
  intro j hj
  rw [lp.inner_single_right]
  simp [row,mul_comm]

theorem sum_bound (x : Seq) (S : Finset ℕ) :
    (∑ i∈S,⟪row A w M hM hw hrow hcol i,x⟫_ℝ ^ 2)≤M^2*‖x‖^2 := by
  have H : Tendsto (fun n:ℕ =>∑ i∈S,(∑ j∈range n,A i j*x j)^2) atTop
      (𝓝 (∑ i∈S,⟪row A w M hM hw hrow hcol i,x⟫_ℝ ^ 2)) :=
    tendsto_finset_sum _ (fun i _=>(row_limit A w M hM hw hrow hcol x i).pow 2)
  exact le_of_tendsto_of_tendsto' H tendsto_const_nhds (fun n=>finite_bound A w M hM hw hrow hcol x S (range n))

theorem act_mem (x : Seq) : Memℓp (fun i=>⟪row A w M hM hw hrow hcol i,x⟫_ℝ) 2 :=
  mem_square (summable_of_sum_range_le (fun _=>sq_nonneg _) (c:=M^2*‖x‖^2)
    (fun n=>sum_bound A w M hM hw hrow hcol x (range n)))

noncomputable def act (x : Seq) : Seq := ⟨_,act_mem A w M hM hw hrow hcol x⟩

theorem act_norm (x : Seq) : ‖act A w M hM hw hrow hcol x‖≤M*‖x‖ := by
  have H := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (act A w M hM hw hrow hcol x))
  have HH : HasSum (fun i => ⟪row A w M hM hw hrow hcol i,x⟫_ℝ ^ 2) (‖act A w M hM hw hrow hcol x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using H
  have HE := le_of_tendsto_of_tendsto' HH.tendsto_sum_nat tendsto_const_nhds (fun n=>sum_bound A w M hM hw hrow hcol x (range n))
  nlinarith [norm_nonneg (act A w M hM hw hrow hcol x),mul_nonneg hM (norm_nonneg x)]

noncomputable def matrixOp : Seq→L[ℝ] Seq :=
  ({toFun := act A w M hM hw hrow hcol
    map_add' := by
      intro x y
      apply lp.ext
      funext i
      exact inner_add_right _ _ _
    map_smul' := by
      intro c x
      apply lp.ext
      funext i
      exact real_inner_smul_right _ _ _} : Seq→ₗ[ℝ] Seq).mkContinuous M (act_norm A w M hM hw hrow hcol)

theorem matrixOp_bound : ‖matrixOp A w M hM hw hrow hcol‖≤M :=
  ContinuousLinearMap.opNorm_le_bound _ hM (act_norm A w M hM hw hrow hcol)

theorem matrixOp_entry (i j : ℕ) :
    matrixOp A w M hM hw hrow hcol (lp.single 2 j (1:ℝ)) i=A i j := by
  change ⟪row A w M hM hw hrow hcol i,lp.single 2 j (1:ℝ)⟫_ℝ=_
  rw [lp.inner_single_right]
  simp [row]

#print axioms matrixOp_bound
#print axioms matrixOp_entry
end HilbertSchurMatrix
