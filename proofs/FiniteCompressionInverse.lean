import FiniteCompressionUnit
import CoerciveCompression
import NuclearTraceFinite

open Matrix Finset NuclearTrace
open scoped InnerProductSpace BigOperators
namespace FiniteCompressionInverse
open FiniteExpDerivative FiniteCrossDerivative CoerciveCompression
set_option maxHeartbeats 1000000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem projection_fixed (b : ι→V) (hb : Orthonormal ℝ b) (i : ι) : projection b (b i)=b i := by
  unfold projection
  simp only [ContinuousLinearMap.sum_apply,rankOne_apply]
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq,hb.1 i]; norm_num
  · intro j hj hji
    rw [hb.2 hji,zero_smul]
  · simp

theorem projection_self_adjoint (b : ι→V) : (projection b).adjoint=projection b := by
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℝ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [projection,ContinuousLinearMap.sum_apply,rankOne_apply,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right]
  apply Finset.sum_congr rfl
  intro i hi
  rw [real_inner_comm y (b i)]
  ring

theorem projection_idem (b : ι→V) (hb : Orthonormal ℝ b) : projection b*projection b=projection b := by
  apply ContinuousLinearMap.ext
  intro x
  change projection b (projection b x)=projection b x
  have E : projection b x=∑ i,⟪b i,x⟫_ℝ • b i := by simp [projection,rankOne_apply]
  rw [E,map_sum]
  simp only [map_smul,projection_fixed b hb]

theorem compression_P_left (b : ι→V) (hb : Orthonormal ℝ b) (T : V→L[ℝ] V) :
    compression b (projection b*T)=compression b T := by
  ext i j
  change ⟪b i,projection b (T (b j))⟫_ℝ=_
  rw [← ContinuousLinearMap.adjoint_inner_left,projection_self_adjoint,projection_fixed b hb]
  rfl

theorem compression_P_right (b : ι→V) (hb : Orthonormal ℝ b) (T : V→L[ℝ] V) :
    compression b (T*projection b)=compression b T := by
  ext i j
  change ⟪b i,T (projection b (b j))⟫_ℝ=_
  rw [projection_fixed b hb]
  rfl

theorem compression_one (b : ι→V) (hb : Orthonormal ℝ b) :
    compression b (1:V→L[ℝ] V)=1 := by
  ext i j
  change ⟪b i,b j⟫_ℝ=(1:Matrix ι ι ℝ) i j
  by_cases hij : i=j
  · subst j
    rw [real_inner_self_eq_norm_sq,hb.1 i,Matrix.one_apply_eq]; norm_num
  · rw [hb.2 hij,Matrix.one_apply_ne hij]

theorem extended_commute (P T : V→L[ℝ] V) (hP : P*P=P) : Commute P (extended P T) := by
  show P*(P*T*P+1-P)=(P*T*P+1-P)*P
  calc
    _ = (P*P)*T*P+P-P*P := by noncomm_ring
    _ = P*T*P+P-P := by rw [hP]
    _ = P*T*(P*P)+P-P*P := by rw [hP]
    _ = _ := by noncomm_ring

theorem commute_inverse (S P : V→L[ℝ] V) (hS : IsUnit S) (hP : Commute P S) :
    Commute P (Ring.inverse S) := by
  show P*Ring.inverse S=Ring.inverse S*P
  have h1 := Ring.mul_inverse_cancel S hS
  have h2 := Ring.inverse_mul_cancel S hS
  calc
    _ = Ring.inverse S*(S*P)*Ring.inverse S := by rw [← mul_assoc,h2,one_mul]
    _ = Ring.inverse S*(P*S)*Ring.inverse S := by rw [hP.eq]
    _ = Ring.inverse S*P*(S*Ring.inverse S) := by noncomm_ring
    _ = _ := by rw [h1,mul_one]

theorem compression_extended (b : ι→V) (hb : Orthonormal ℝ b) (W : V→L[ℝ] V) :
    compression b (extended (projection b) W)=compression b W := by
  ext i j
  unfold extended
  simp only [compression,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.one_apply,projection_fixed b hb,inner_sub_right,inner_add_right,add_sub_cancel_right]
  rw [← ContinuousLinearMap.adjoint_inner_left,projection_self_adjoint,projection_fixed b hb]

theorem compressed_inverse (b : ι→V) (hb : Orthonormal ℝ b) (W : V→L[ℝ] V)
    (hS : IsUnit (extended (projection b) W)) :
    (compression b W*compression b (Ring.inverse (extended (projection b) W))=1) ∧
    (compression b (Ring.inverse (extended (projection b) W))*compression b W=1) := by
  let P := projection b
  let S := extended P W
  let D := Ring.inverse S
  have hP := projection_idem b hb
  have hPS := (extended_commute P W hP).eq
  have hPD := (commute_inverse S P hS (extended_commute P W hP)).eq
  have hSD := Ring.mul_inverse_cancel S hS
  have hDS := Ring.inverse_mul_cancel S hS
  have hSC : compression b S=compression b W := compression_extended b hb W
  change (compression b W*compression b D=1) ∧ (compression b D*compression b W=1)
  rw [← hSC,compression_mul,compression_mul]
  have H1 : S*P*D=P := by rw [← hPS,mul_assoc,hSD,mul_one]
  have H2 : D*P*S=P := by rw [← hPD,mul_assoc,hDS,mul_one]
  rw [H1,H2]
  have HC : compression b P=1 := by
    change compression b (projection b)=1
    simpa using (compression_P_right b hb (1:V→L[ℝ] V)).trans (compression_one b hb)
  exact ⟨HC,HC⟩

#print axioms compression_extended
#print axioms compressed_inverse
end FiniteCompressionInverse
