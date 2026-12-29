import HilbertBelowCounterterm
import HilbertBelowGammaIntegralIdentity
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowLinearU
open HilbertBelowScalarIntegrals HilbertBelowLogGammaKernel HilbertBelowGammaDominated HilbertBelowGammaIntegralIdentity HilbertBelowCounterterm TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def reg (d t:ℝ):ℝ:=u d t/(2*Real.sinh (t/2))-(if t<1 then (d-1/2)/t else 0)

theorem counterterm_integrable:
    IntegrableOn (fun t:ℝ=>k t-(if t<1 then 1/t else 0)) (Ioi 0):=by
  have HI:IntegrableOn (fun t:ℝ=>k t-1/t) (Ioo 0 1):=(integrableOn_Ioc_iff_integrableOn_Ioo).mp near_integrable
  have HTi:IntegrableOn k (Ici 1):=(integrableOn_Ici_iff_integrableOn_Ioi).mpr tail_integrable
  have HE:Ioo (0:ℝ) 1∪Ici 1=Ioi 0:=by
    ext t
    constructor
    · rintro (h|h)
      · exact h.1
      · exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1) h
    · intro h
      by_cases h1:t<1
      · exact Or.inl ⟨h,h1⟩
      · exact Or.inr (le_of_not_gt h1)
  rw [← HE,integrableOn_union]
  refine ⟨HI.congr ?_,HTi.congr ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [if_pos ht.2]
  · filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
    rw [if_neg (not_lt_of_ge ht),sub_zero]

theorem reg_eq (d t:ℝ) (ht:0<t):
    reg d t=fu (1/2+d) t/(1-Real.exp (-t))+(d-1/2)*(k t-(if t<1 then 1/t else 0)):=by
  have Hden:0<1-Real.exp (-t):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hs:0<Real.sinh (t/2):=Real.sinh_pos_iff.mpr (by linarith)
  have E:1/(2*Real.sinh (t/2))=Real.exp (-t/2)/(1-Real.exp (-t)):=by
    have H:Real.exp (-t)=(Real.exp (t/2))⁻¹*(Real.exp (t/2))⁻¹:=by
      simp_rw [← Real.exp_neg];rw [← Real.exp_add];congr 1;ring
    rw [H,show -t/2= -(t/2) by ring,Real.exp_neg,Real.sinh_eq,Real.exp_neg]
    let p:=Real.exp (t/2)
    have hp:1<p:=Real.one_lt_exp_iff.mpr (by linarith)
    change 1/(2*((p-p⁻¹)/2))=p⁻¹/(1-p⁻¹*p⁻¹)
    field_simp [show p≠0 by linarith,show p^2-1≠0 by nlinarith]
    <;> ring
  unfold reg u fu frullani k
  rw [show - (1/2:ℝ)*t= -t/2 by ring,show -(1/2+d)*t=(-t/2)+(-d*t) by ring,Real.exp_add,
      show -1*t=(-t/2)+(-t/2) by ring,Real.exp_add]
  rw [div_eq_mul_inv,show (2*Real.sinh (t/2))⁻¹=Real.exp (-t/2)/(1-Real.exp (-t)) by simpa [one_div] using E]
  by_cases h:t<1 <;> simp only [h,if_true,if_false] <;> ring

theorem reg_integrable (d:ℝ) (hd:0<d):IntegrableOn (reg d) (Ioi 0):=by
  have H:IntegrableOn (fun t=>fu (1/2+d) t/(1-Real.exp (-t))+(d-1/2)*(k t-(if t<1 then 1/t else 0))) (Ioi 0):=
    (fu_over_integrable _ (by positivity)).add (counterterm_integrable.const_mul _)
  apply H.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact (reg_eq d t ht).symm

theorem regularized_u (d:ℝ) (hd:0<d):
    (d-1/2)*(Real.log 4+Real.eulerMascheroniConstant)+(∫ t in Ioi (0:ℝ),reg d t)=
      (d-1/2)*Real.log 4-Real.log (Real.Gamma (1/2+d)):=by
  have E:(reg d)=ᵐ[volume.restrict (Ioi 0)] fun t=>fu (1/2+d) t/(1-Real.exp (-t))+(d-1/2)*(k t-(if t<1 then 1/t else 0)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact reg_eq d t ht
  rw [integral_congr_ae E,integral_add (fu_over_integrable _ (by positivity)) (counterterm_integrable.const_mul _),
    integral_const_mul,counterterm_zero,gamma_kernel_integral _ (by positivity)]
  ring

#print axioms counterterm_integrable
#print axioms reg_eq
#print axioms reg_integrable
#print axioms regularized_u
end HilbertBelowLinearU
