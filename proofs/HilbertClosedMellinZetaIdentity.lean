import HilbertClosedConstantMellinTerms
import HilbertClosedConstantMellinAnalytic
import HilbertHurwitzDuplication
import HilbertMellinNormalizedReal
open Complex Set Filter MeasureTheory
open scoped Topology
namespace HilbertClosedMellinZetaIdentity
open HilbertClosedConstantMellinTerms HilbertClosedConstantIntegral HilbertClosedConstantMellinBounds HilbertMellinIntegrableGeometric HilbertMellinScaleReal HilbertMellinNormalizedReal HilbertMellinRegularizedDerivative HilbertHurwitzDuplication HilbertZetaPoleCleared
set_option maxHeartbeats 1600000

noncomputable def hq (q:ℝ) (z:ℂ):ℂ:=HZ (q:UnitAddCircle) z
noncomputable def wp (q:ℝ) (z:ℂ):ℂ:=hq q (z-1)-(q:ℂ)*hq q z
noncomputable def Expr (z:ℂ):ℂ:=
  3/2*wp 1 z+1/2*hq 1 z-1/2-4*(2:ℂ)^(-z)*(wp (1/4) z+wp (3/4) z)+2*(2:ℂ)^(-z)*wp 1 z
noncomputable def M (z:ℂ):ℂ:=normalized (fun t=>(R0 t:ℂ)) (1/8) z

theorem ff_integrable (s:ℝ) (hs:2<s):IntegrableOn (fun t:ℝ=>t^(s-1)*ff t) (Ioi 0):=by
  have H1:IntegrableOn (fun t=>t^(s-1)*W 1 t) (Ioi 0):=W_integrable 1 s (by norm_num) hs
  have H2:IntegrableOn (fun t=>t^(s-1)*G 1 t) (Ioi 0):=G_integrable 1 s (by norm_num) (by linarith)
  have H3:IntegrableOn (fun t=>t^(s-1)*Real.exp (-t)) (Ioi 0):=by
    convert Real.GammaIntegral_convergent (show 0<s by linarith) using 1
    funext t;ring
  have H4:IntegrableOn (fun t=>t^(s-1)*W (1/4) (2*t)) (Ioi 0):=integrable_scale _ s 2 (by norm_num) (W_integrable _ _ (by norm_num) hs)
  have H5:IntegrableOn (fun t=>t^(s-1)*W (3/4) (2*t)) (Ioi 0):=integrable_scale _ s 2 (by norm_num) (W_integrable _ _ (by norm_num) hs)
  have H6:IntegrableOn (fun t=>t^(s-1)*W 1 (2*t)) (Ioi 0):=integrable_scale _ s 2 (by norm_num) H1
  have E1:IntegrableOn (fun t=>3/2*(t^(s-1)*W 1 t)) (Ioi 0):=H1.const_mul _
  have E2:IntegrableOn (fun t=>1/2*(t^(s-1)*G 1 t)) (Ioi 0):=H2.const_mul _
  have E3:IntegrableOn (fun t=>1/2*(t^(s-1)*Real.exp (-t))) (Ioi 0):=H3.const_mul _
  have E4:IntegrableOn (fun t=>4*((t^(s-1)*W (1/4) (2*t))+(t^(s-1)*W (3/4) (2*t)))) (Ioi 0):=(H4.add H5).const_mul _
  have E6:IntegrableOn (fun t=>2*(t^(s-1)*W 1 (2*t))) (Ioi 0):=H6.const_mul _
  have H:IntegrableOn (fun t=>3/2*(t^(s-1)*W 1 t)+1/2*(t^(s-1)*G 1 t)-1/2*(t^(s-1)*Real.exp (-t))-4*((t^(s-1)*W (1/4) (2*t))+(t^(s-1)*W (3/4) (2*t)))+2*(t^(s-1)*W 1 (2*t))) (Ioi 0):=((((E1.add E2).sub E3).sub E4).add E6)
  apply H.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [ff_terms t ht]
  ring

theorem M_real (s:ℝ) (hs:2<s):M (s:ℂ)=Expr s:=by
  have H:=normalized_eq_real ff s (1/8) (by linarith) (ff_integrable s hs)
  have E:(fun t:ℝ=>(ff t:ℂ)-((if t<1 then 1/8 else 0:ℝ):ℂ))=(fun t:ℝ=>(R0 t:ℂ)):=by
    funext t;unfold R0;push_cast;rfl
  rw [E] at H
  rw [show ((1/8:ℝ):ℂ)=(1/8:ℂ) by norm_num] at H
  change M (s:ℂ)=_ at H
  rw [ff_integral s hs] at H
  have hG:Real.Gamma s≠0:=(Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [mul_div_cancel_right₀ _ hG] at H
  have HS (q:ℝ) (h0:0<q) (h1:q≤1) : (S q s:ℂ)=hq q s:=rS_eq q s h0 h1 (by linarith)
  have HS1 (q:ℝ) (h0:0<q) (h1:q≤1) : (S q (s-1):ℂ)=hq q ((s:ℂ)-1):=by
    simpa using rS_eq q (s-1) h0 h1 (by linarith)
  have HW (q:ℝ) (h0:0<q) (h1:q≤1) : (WS q s:ℂ)=wp q s:=by
    unfold WS wp
    push_cast
    rw [HS q h0 h1,HS1 q h0 h1]
  rw [H]
  push_cast
  rw [HW 1 (by norm_num) (by norm_num),HS 1 (by norm_num) (by norm_num),HW (1/4) (by norm_num) (by norm_num),HW (3/4) (by norm_num) (by norm_num),Complex.ofReal_cpow (by norm_num:0≤(2:ℝ))]
  norm_num [Expr]

#print axioms ff_integrable
#print axioms M_real
end HilbertClosedMellinZetaIdentity
