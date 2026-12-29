import Hilbert18AmplitudeScalarQuad
open Set Filter MeasureTheory
namespace Hilbert18LogConstantQuad
open HilbertStatement HilbertCriticalConstants Hilbert18UniformPositiveRate Hilbert18AmplitudeIntegralBounds Hilbert18AmplitudeMomentQuad Hilbert18AmplitudeScalarQuad
set_option maxHeartbeats 700000

theorem reg_integral_difference (a:ℝ):
    (∫ t in Ioi (0:ℝ),LIntegrand a t)-(∫ t in Ioi (0:ℝ),LIntegrand 0 t)=∫ t in Ioi (0:ℝ),dr a t:=by
  rw [← integral_sub (LIntegrand_integrable a) (LIntegrand_integrable 0)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  unfold dr LIntegrand v0 exponent
  split_ifs <;> ring

theorem logConstant_quad (α:ℝ)(hα:1/2≤α):
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,|logConstant a α-logConstant 0 α|≤C*a^2:=by
  obtain ⟨B,hB,HB⟩:=reg_integral_quad
  obtain ⟨D,hD,HD⟩:=logS_quad
  let b:=α-1/2
  have hb:0≤b:=by dsimp [b];linarith
  refine ⟨|Real.log 4+Real.eulerMascheroniConstant|/2+B+D/4+48*Real.exp 1+4*(b+1)*Real.exp 1,by positivity,?_⟩
  intro a ha
  by_cases h:a=0
  · simp [h]
  have E:logConstant a α-logConstant 0 α=
    a^2/2*(Real.log 4+Real.eulerMascheroniConstant)+(∫ t in Ioi (0:ℝ),dr a t)+
    (Real.log (S a)-Real.log (S 0))/4+(Qv a-Qv 0)+(J a b-J 0 b):=by
    unfold logConstant
    rw [if_neg h,if_pos rfl]
    unfold Lstar Lcrit
    change _=_
    rw [← S_eq a h,← S_zero,← reg_integral_difference a]
    unfold LIntegrand v0 exponent b
    ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (j_quad a b hb)).trans ?_
  refine (add_le_add (add_le_add (abs_add_le _ _) (q_quad a ha.1 ha.2)) (le_refl _)).trans ?_
  refine (add_le_add (add_le_add (add_le_add (abs_add_le _ _) (show |(Real.log (S a)-Real.log (S 0))/4|≤D*a^2/4 by rw [abs_div,abs_of_pos (by norm_num:0<(4:ℝ))];exact div_le_div_of_nonneg_right (HD a ha) (by norm_num))) (le_refl _)) (le_refl _)).trans ?_
  rw [abs_mul,abs_of_nonneg (by positivity :0≤a^2/2)]
  linarith [HB a ha]

#print axioms reg_integral_difference
#print axioms logConstant_quad
end Hilbert18LogConstantQuad
