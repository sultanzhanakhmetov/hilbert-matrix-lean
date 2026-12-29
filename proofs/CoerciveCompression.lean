import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open Filter
open scoped Topology InnerProductSpace
namespace CoerciveCompression
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem coercive_bound (A : V→L[ℝ] V) (m : ℝ) (hm : 0<m)
    (hA : ∀ x, m*‖x‖^2≤⟪A x,x⟫_ℝ) (x : V) : m*‖x‖≤‖A x‖ := by
  by_cases hx : 0<‖x‖
  · apply (mul_le_mul_iff_of_pos_right hx).mp
    calc
      _ = m*‖x‖^2 := by ring
      _ ≤ ⟪A x,x⟫_ℝ := hA x
      _ ≤ _ := real_inner_le_norm _ _
  · have H : x=0 := by simpa using hx
    simp [H]

theorem coercive_unit (A : V→L[ℝ] V) (m : ℝ) (hm : 0<m)
    (hA : ∀ x, m*‖x‖^2≤⟪A x,x⟫_ℝ) : IsUnit A := by
  let B : V→L[ℝ] V→L[ℝ] ℝ := (innerSL ℝ).comp A
  have HB : IsCoercive B := ⟨m,hm,fun x => by
    change m*‖x‖*‖x‖≤⟪A x,x⟫_ℝ
    rw [mul_assoc,← pow_two]
    exact hA x⟩
  let el := HB.continuousLinearEquivOfBilin
  have HE : (el : V→L[ℝ] V)=A := by
    apply ContinuousLinearMap.ext
    intro x
    apply ext_inner_right ℝ
    intro y
    exact HB.continuousLinearEquivOfBilin_apply x y
  refine ⟨⟨A,(el.symm : V→L[ℝ] V),?_,?_⟩,rfl⟩
  · rw [← HE]
    ext x
    exact el.apply_symm_apply x
  · rw [← HE]
    ext x
    exact el.symm_apply_apply x

theorem inverse_bound (A : V→L[ℝ] V) (m : ℝ) (hm : 0<m)
    (hA : ∀ x, m*‖x‖^2≤⟪A x,x⟫_ℝ) : ‖Ring.inverse A‖≤m⁻¹ := by
  have HU := coercive_unit A m hm hA
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hm.le)
  intro x
  have H := coercive_bound A m hm hA (Ring.inverse A x)
  have HE := congrArg (fun T : V→L[ℝ] V => T x) (Ring.mul_inverse_cancel A HU)
  change A (Ring.inverse A x)=x at HE
  rw [HE] at H
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ hm).mpr (by simpa [mul_comm] using H)

noncomputable def extended (P T : V→L[ℝ] V) : V→L[ℝ] V := P*T*P+1-P

theorem proj_inner (P : V→L[ℝ] V) (hP : P.adjoint=P) (hPP : P*P=P) (x : V) :
    ⟪P x,x⟫_ℝ=‖P x‖^2 := by
  have H := congrArg (fun T : V→L[ℝ] V => T x) hPP
  change P (P x)=P x at H
  rw [← real_inner_self_eq_norm_sq,← P.adjoint_inner_left,hP,H]

theorem extended_coercive (P T : V→L[ℝ] V) (hP : P.adjoint=P) (hPP : P*P=P)
    (m : ℝ) (hm : m≤1) (hm0 : 0≤m)
    (hT : ∀ x, m*‖P x‖^2≤⟪T (P x),P x⟫_ℝ) (x : V) :
    m*‖x‖^2≤⟪extended P T x,x⟫_ℝ := by
  have H1 := proj_inner P hP hPP x
  have H2 : ⟪P (T (P x)),x⟫_ℝ=⟪T (P x),P x⟫_ℝ := by
    rw [← P.adjoint_inner_left,hP]
  have H3 : ‖P x‖≤‖x‖ := by
    by_cases hx : 0<‖P x‖
    · have H := real_inner_le_norm (P x) x
      rw [H1,pow_two] at H
      exact (mul_le_mul_iff_of_pos_left hx).mp H
    · have H : P x=0 := by simpa using hx
      simp [H]
  have H4 : 0≤‖x‖^2-‖P x‖^2 := sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) H3 2)
  have H5 := mul_le_mul_of_nonneg_right hm H4
  unfold extended
  simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.one_apply,inner_sub_left,inner_add_left,H1,H2,real_inner_self_eq_norm_sq]
  nlinarith [hT x]

#print axioms coercive_unit
#print axioms inverse_bound
#print axioms extended_coercive
end CoerciveCompression
