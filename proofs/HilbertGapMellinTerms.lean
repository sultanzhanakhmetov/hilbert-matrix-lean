import HilbertGapKernel
import HilbertClosedConstantMellinTerms
open Set Filter MeasureTheory
namespace HilbertGapMellinTerms
open HilbertGapKernel HilbertMellinIntegrableGeometric HilbertClosedConstantMellinTerms HilbertMellinScaleReal
set_option maxHeartbeats 1400000

noncomputable def B (t:ℝ):ℝ:=1-V t
noncomputable def U (t:ℝ):ℝ:=G 1 t+W 1 t

theorem U_eq (t:ℝ) (ht:0<t):U t=q t/(1-q t)^2:=by
  unfold U G W q
  simp only [neg_one_mul]
  have h:1-Real.exp (-t)≠0:=(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  field_simp [h]
  <;> ring

theorem q_scale (t:ℝ) (n:ℕ):q ((n:ℝ)*t)=(q t)^n:=by
  unfold q
  rw [← Real.exp_nat_mul]
  congr 1
  ring

theorem B_terms (t:ℝ) (ht:0<t):B t=U t-3*U (2*t)-4*U (4*t)+G (1/4) (4*t)-G (3/4) (4*t):=by
  unfold B
  rw [V_q,U_eq t ht,U_eq (2*t) (by linarith),U_eq (4*t) (by linarith)]
  have E2:q (2*t)=(q t)^2:=by simpa using q_scale t 2
  have E4:q (4*t)=(q t)^4:=by simpa using q_scale t 4
  rw [E2,E4]
  unfold G
  rw [show -(1/4:ℝ)*(4*t)=-t by ring,show -(3/4:ℝ)*(4*t)=(3:ℝ)*(-t) by ring]
  have E3:Real.exp ((3:ℝ)*(-t))=(q t)^3:=by unfold q;rw [← Real.exp_nat_mul];norm_num
  have EE4:Real.exp (-(4*t))=(q t)^4:=E4
  rw [E3,EE4]
  change 1-(1-q t/(1+q t)^2-q t^2/(1+q t^2)^2-q t/(1+q t^2))=
      q t/(1-q t)^2-3*(q t^2/(1-q t^2)^2)-4*(q t^4/(1-q t^4)^2)+q t/(1-q t^4)-q t^3/(1-q t^4)
  have hq:0<q t:=Real.exp_pos _
  have hq1:q t<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have hq2:q t^2<1:=by nlinarith [mul_pos hq (sub_pos.mpr hq1)]
  have hq4:q t^4<1:=by nlinarith [mul_pos (sq_pos_of_pos hq) (sub_pos.mpr hq2)]
  field_simp [(sub_pos.mpr hq1).ne',(sub_pos.mpr hq2).ne',(sub_pos.mpr hq4).ne',
    show 1+q t≠0 by positivity,show 1+q t^2≠0 by positivity]
  <;> ring

theorem U_integrable (s:ℝ) (hs:2<s):IntegrableOn (fun t:ℝ=>t^(s-1)*U t) (Ioi 0):=by
  simp_rw [U,mul_add]
  exact (G_integrable 1 s (by norm_num) (by linarith)).add (W_integrable 1 s (by norm_num) hs)

theorem U_eval (s:ℝ) (hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*U t)=S 1 (s-1)*Real.Gamma s:=by
  simp_rw [U,mul_add]
  rw [integral_add (G_integrable 1 s (by norm_num) (by linarith)) (W_integrable 1 s (by norm_num) hs),G_eval 1 s (by norm_num) (by linarith),W_eval 1 s (by norm_num) hs]
  unfold WS
  ring

theorem B_integrable (s:ℝ) (hs:2<s):IntegrableOn (fun t:ℝ=>t^(s-1)*B t) (Ioi 0):=by
  have H1:=U_integrable s hs
  have H2:IntegrableOn (fun t=>3*(t^(s-1)*U (2*t))) (Ioi 0):=(integrable_scale U s 2 (by norm_num) H1).const_mul _
  have H3:IntegrableOn (fun t=>4*(t^(s-1)*U (4*t))) (Ioi 0):=(integrable_scale U s 4 (by norm_num) H1).const_mul _
  have H4:=integrable_scale (G (1/4)) s 4 (by norm_num) (G_integrable _ _ (by norm_num) (by linarith:1<s))
  have H5:=integrable_scale (G (3/4)) s 4 (by norm_num) (G_integrable _ _ (by norm_num) (by linarith:1<s))
  have H:IntegrableOn (fun t:ℝ=>t^(s-1)*U t-3*(t^(s-1)*U (2*t))-4*(t^(s-1)*U (4*t))+t^(s-1)*G (1/4) (4*t)-t^(s-1)*G (3/4) (4*t)) (Ioi 0):=((((H1.sub H2).sub H3).add H4).sub H5)
  apply H.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [B_terms t ht]
  ring

theorem B_eval (s:ℝ) (hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*B t)=
      ((1-3*(2:ℝ)^(-s)-4*(4:ℝ)^(-s))*S 1 (s-1)+(4:ℝ)^(-s)*(S (1/4) s-S (3/4) s))*Real.Gamma s:=by
  have H1:=U_integrable s hs
  have H2:IntegrableOn (fun t=>3*(t^(s-1)*U (2*t))) (Ioi 0):=(integrable_scale U s 2 (by norm_num) H1).const_mul _
  have H3:IntegrableOn (fun t=>4*(t^(s-1)*U (4*t))) (Ioi 0):=(integrable_scale U s 4 (by norm_num) H1).const_mul _
  have H4:=integrable_scale (G (1/4)) s 4 (by norm_num) (G_integrable _ _ (by norm_num) (by linarith:1<s))
  have H5:=integrable_scale (G (3/4)) s 4 (by norm_num) (G_integrable _ _ (by norm_num) (by linarith:1<s))
  have E:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),t^(s-1)*B t=t^(s-1)*U t-3*(t^(s-1)*U (2*t))-4*(t^(s-1)*U (4*t))+t^(s-1)*G (1/4) (4*t)-t^(s-1)*G (3/4) (4*t):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [B_terms t ht];ring
  rw [integral_congr_ae E]
  have E12:IntegrableOn (fun t=>t^(s-1)*U t-3*(t^(s-1)*U (2*t))) (Ioi 0):=H1.sub H2
  have E123:IntegrableOn (fun t=>t^(s-1)*U t-3*(t^(s-1)*U (2*t))-4*(t^(s-1)*U (4*t))) (Ioi 0):=E12.sub H3
  have E1234:IntegrableOn (fun t=>t^(s-1)*U t-3*(t^(s-1)*U (2*t))-4*(t^(s-1)*U (4*t))+t^(s-1)*G (1/4) (4*t)) (Ioi 0):=E123.add H4
  rw [integral_sub E1234 H5,integral_add E123 H4,integral_sub E12 H3,integral_sub H1 H2]
  simp_rw [integral_const_mul]
  rw [U_eval s hs,integral_scale U s 2 (by norm_num),integral_scale U s 4 (by norm_num),U_eval s hs,
    integral_scale (G (1/4)) s 4 (by norm_num),integral_scale (G (3/4)) s 4 (by norm_num),
    G_eval (1/4) s (by norm_num) (by linarith),G_eval (3/4) s (by norm_num) (by linarith)]
  ring

#print axioms U_eq
#print axioms q_scale
#print axioms B_terms
#print axioms U_integrable
#print axioms U_eval
#print axioms B_integrable
#print axioms B_eval
end HilbertGapMellinTerms
