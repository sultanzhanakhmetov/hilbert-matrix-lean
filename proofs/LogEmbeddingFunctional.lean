import LogEmbeddingLimit
import ReferenceLinearTrace
import NuclearStrong

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingFunctional
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingStrong LogEmbeddingOperator LogEmbeddingLimit
open GreenTraceShift GreenChebyshev GreenSmoothFunctional ChebyshevDifference
open NuclearTrace NuclearSeries
set_option maxHeartbeats 1000000

local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

noncomputable def lift (n : ℕ) (A : Seq→L[ℝ] Seq) : H→L[ℝ] H :=
  (E n).comp (A.comp (E n).adjoint)

theorem lift_norm (n : ℕ) (A : Seq→L[ℝ] Seq) : ‖lift n A‖≤‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro f
  change ‖E n (A ((E n).adjoint f))‖≤_
  rw [show ‖E n (A ((E n).adjoint f))‖=‖A ((E n).adjoint f)‖ from (embed n).norm_map _]
  have H := (E n).adjoint.le_opNorm f
  rw [ContinuousLinearMap.adjoint.norm_map] at H
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (H.trans ?_) (norm_nonneg _))
  simpa using mul_le_mul_of_nonneg_right (E_norm n) (norm_nonneg f)

theorem lift_add (n : ℕ) (A B : Seq→L[ℝ] Seq) : lift n (A+B)=lift n A+lift n B := by
  ext f
  simp [lift,map_add]

theorem lift_sub (n : ℕ) (A B : Seq→L[ℝ] Seq) : lift n (A-B)=lift n A-lift n B := by
  ext f
  simp [lift,map_sub]

theorem lift_smul (n : ℕ) (c : ℝ) (A : Seq→L[ℝ] Seq) : lift n (c • A)=c • lift n A := by
  ext f
  simp [lift,map_smul]

theorem lift_mul (n : ℕ) (A B : Seq→L[ℝ] Seq) : lift n (A*B)=lift n A*lift n B := by
  apply ContinuousLinearMap.ext
  intro f
  change E n (A (B ((E n).adjoint f)))=E n (A ((E n).adjoint (E n (B ((E n).adjoint f)))))
  have H := congrArg (fun C : Seq→L[ℝ] Seq => C (B ((E n).adjoint f))) (E_adjoint_self n)
  change (E n).adjoint (E n (B ((E n).adjoint f)))=B ((E n).adjoint f) at H
  rw [H]

theorem lift_one (n : ℕ) : lift n 1=P n := by ext f; rfl

noncomputable def Xlim (α : ℝ) (ha : 1/2≤α) : H→L[ℝ] H := (1/2:ℝ) • limOp α ha-1

theorem X_strong (α : ℝ) (ha : 1/2≤α) (f : H) :
    Tendsto (fun n => lift n (X α ha) f) atTop (𝓝 (Xlim α ha f)) := by
  have H := ((K_strong α ha f).const_smul (1/2:ℝ)).sub (P_strong f)
  simpa [X, Xlim, lift_sub,lift_smul,lift_one,K,lift] using H

theorem X_norm (α : ℝ) (ha : 1/2≤α) (n : ℕ) : ‖lift n (X α ha)‖≤1 :=
  (lift_norm n _).trans (by simpa [T] using T_norm_bound α ha 1)

theorem T_strong (α : ℝ) (ha : 1/2≤α) (m : ℕ) (f : H) :
    Tendsto (fun n => lift n (T (X α ha) m) f) atTop (𝓝 (T (Xlim α ha) m f)) := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero => simpa [T,lift_one] using P_strong f
  | one => simpa [T] using X_strong α ha f
  | more m ih₀ ih₁ =>
    have HT := strong_mul 1 (X_norm α ha) (X_strong α ha) ih₁ f
    have HH := (HT.add HT).sub (ih₀ f)
    simp only [T,two_mul,add_mul,lift_add,lift_sub,lift_mul,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply]
    exact HH

theorem Tlim_norm (α : ℝ) (ha : 1/2≤α) (m : ℕ) : ‖T (Xlim α ha) m‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  apply le_of_tendsto (T_strong α ha m f).norm
  filter_upwards with n
  exact ((lift n (T (X α ha) m)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((lift_norm n _).trans (T_norm_bound α ha m)) (norm_nonneg _))

noncomputable def slim (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) : H→L[ℝ] H :=
  (a0 U) • 1+∑' m : ℕ, a U m • T (Xlim α ha) (m+1)

theorem slim_sum (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) :
    Summable (fun m => a U m • T (Xlim α ha) (m+1)) := by
  apply Summable.of_norm_bounded (coeff_summable _ (a_weighted U hU))
  intro m
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Tlim_norm α ha _)

theorem eval_tsum_clm {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (A : ℕ→F→L[ℝ] G) (h : Summable A) (f : F) :
    (∑' m,A m) f=∑' m,A m f :=
  ((ContinuousLinearMap.apply ℝ G f).hasSum h.hasSum).tsum_eq.symm

theorem smooth_lift_apply (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (n : ℕ) (f : H) :
    lift n (smoothOp α ha U) f=(a0 U) • (P n f)+
      ∑' m, (a U m) • (lift n (T (X α ha) (m+1)) f) := by
  rw [smoothOp,lift_add,lift_smul,lift_one]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply]
  congr 1
  unfold chebOp
  change E n ((∑' m, a U m • T (X α ha) (m+1)) ((E n).adjoint f))=_
  rw [eval_tsum_clm _ (chebOp_summable α ha _ (a_weighted U hU))]
  have HS0 := (ContinuousLinearMap.apply ℝ Seq ((E n).adjoint f)).hasSum (chebOp_summable α ha (a U) (a_weighted U hU)).hasSum
  change HasSum (fun m => (a U m • T (X α ha) (m+1)) ((E n).adjoint f)) _ at HS0
  have HS := HS0.summable
  rw [← ((E n).hasSum HS.hasSum).tsum_eq]
  apply tsum_congr
  intro m
  simp [lift,map_smul]

theorem U_strong (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (f : H) :
    Tendsto (fun n => lift n (smoothOp α ha U) f) atTop (𝓝 (slim α ha U f)) := by
  simp_rw [smooth_lift_apply α ha U hU]
  unfold slim
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.one_apply]
  rw [eval_tsum_clm _ (slim_sum α ha U hU)]
  simp only [ContinuousLinearMap.smul_apply]
  apply ((P_strong f).const_smul (a0 U)).add
  apply tendsto_tsum_of_dominated_convergence (bound:=fun m => |a U m| * ‖f‖)
    ((coeff_summable _ (a_weighted U hU)).mul_right _)
  · intro m
    exact (T_strong α ha (m+1) f).const_smul _
  · filter_upwards with n m
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((lift n (T (X α ha) (m+1))).le_opNorm f).trans
      (by simpa using mul_le_mul_of_nonneg_right ((lift_norm n _).trans (T_norm_bound α ha _)) (norm_nonneg f))

#print axioms lift_mul
#print axioms T_strong
#print axioms Tlim_norm
#print axioms U_strong
end LogEmbeddingFunctional
