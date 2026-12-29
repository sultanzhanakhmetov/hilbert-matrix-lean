import Hilbert18BarnesTerms
import Hilbert18HurwitzExtended
open Set Filter MeasureTheory Finset
open scoped BigOperators
namespace Hilbert18BarnesMellin
open Hilbert18BarnesTerms Hilbert18BarnesKernel HilbertClosedConstantMellinTerms HilbertMellinIntegrableGeometric HilbertMellinScaleReal
set_option maxHeartbeats 1500000
noncomputable def U (q t:ℝ):ℝ:=Real.exp (-q*t)/(1-Real.exp (-t))^2

theorem U_sum (q t:ℝ)(ht:0<t):U q t=G q t+W q t:=by
  unfold U G W
  field_simp [(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith : -t<0))).ne']
  <;> ring

theorem U_integrable (q s:ℝ)(hq:0<q)(hs:2<s):
    IntegrableOn (fun t=>t^(s-1)*U q t) (Ioi 0):=by
  apply ((G_integrable q s hq (by linarith)).add (W_integrable q s hq hs)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp only [Pi.add_apply]
  rw [U_sum q t ht]
  ring

theorem U_eval (q s:ℝ)(hq:0<q)(hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*U q t)=(S q (s-1)+(1-q)*S q s)*Real.Gamma s:=by
  have E:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),t^(s-1)*U q t=t^(s-1)*G q t+t^(s-1)*W q t:=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [U_sum q t ht];ring
  rw [integral_congr_ae E,integral_add (G_integrable q s hq (by linarith)) (W_integrable q s hq hs),G_eval q s hq (by linarith),W_eval q s hq hs]
  unfold WS
  ring

theorem F_mellin (d b s:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*F d b t)=
    Real.Gamma s * (2:ℝ)^(-s)*∑ i:Fin 26,(terms d b i).1*(S ((terms d b i).2/2) (s-1)+(1-(terms d b i).2/2)*S ((terms d b i).2/2) s):=by
  let q:=fun i:Fin 26=>(terms d b i).2/2
  let c:=fun i:Fin 26=>(terms d b i).1
  have hq(i:Fin 26):0<q i:=div_pos (exponents_pos d b hd hd2 hb i) (by norm_num)
  have H(i:Fin 26):IntegrableOn (fun t=>c i*(t^(s-1)*U (q i) (2*t))) (Ioi 0):=
    (integrable_scale _ s 2 (by norm_num) (U_integrable _ s (hq i) hs)).const_mul _
  have E(t:ℝ):t^(s-1)*F d b t=∑ i:Fin 26,c i*(t^(s-1)*U (q i) (2*t)):=by
    rw [F_terms,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold U q c
    rw [show -((terms d b i).2/2)*(2*t)=-(terms d b i).2*t by ring,show -(2*t)=-2*t by ring]
    ring
  simp_rw [E]
  rw [integral_finset_sum _ (fun i _=>H i)]
  simp_rw [integral_const_mul,integral_scale _ _ _ (by norm_num:0<(2:ℝ)),U_eval _ s (hq _) hs]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp [q,c]
  ring

#print axioms U_sum
#print axioms U_integrable
#print axioms U_eval
#print axioms F_mellin
end Hilbert18BarnesMellin
