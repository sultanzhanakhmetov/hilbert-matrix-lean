import Hilbert18BarnesTail
import Hilbert18BarnesBounds
import Hilbert18BarnesDerivative
import HilbertMellinNormalizedReal
open Complex Set Filter MeasureTheory Asymptotics Finset
open scoped Topology
namespace Hilbert18BarnesContinuation
open Hilbert18BarnesTail Hilbert18BarnesBounds Hilbert18BarnesDerivative Hilbert18BarnesZeta Hilbert18BarnesRegular Hilbert18BarnesKernel HilbertBelowKernel HilbertMellinRegularizedDerivative HilbertMellinNormalizedReal
set_option maxHeartbeats 350000

noncomputable def M (d b:ℝ)(s:ℂ):ℂ:=normalized (fun t=>(R d b t:ℂ)) (w0 d:ℂ) s

theorem R_bigO_top (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    (fun t:ℝ=>(R d b t:ℂ)) =O[atTop] (fun t:ℝ=>Real.exp (-(Hilbert18BarnesTail.eta d)*t)):=by
  apply IsBigO.of_bound (Ctail d b)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  rw [R,if_neg (not_lt_of_ge ht),sub_zero,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact F_tail d b t hd hd2 hb ht

theorem R_integrable (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):
    IntegrableOn (R d b) (Ioi 0):=by
  rw [← Ioc_union_Ioi_eq_Ioi (show (0:ℝ)≤1 by norm_num),integrableOn_union]
  skip
  constructor
  · have Hcont:Continuous (Fr d b):=continuous_iff_continuousAt.mpr (fun t=>(Fr_analytic d b t).continuousAt)
    have HI0:IntegrableOn (Fr d b) (Icc (0:ℝ) 1):=Hcont.integrableOn_Icc
    have HI:IntegrableOn (Fr d b) (Ioc 0 1):=HI0.mono_set Ioc_subset_Icc_self
    skip
    have Hcut:IntegrableOn (fun t:ℝ=>if t<1 then w0 d else 0) (Ioc 0 1):=by
      have Hconst:IntegrableOn (fun _:ℝ=>w0 d) (Ioc (0:ℝ) 1):=integrableOn_const (by simp)
      apply Hconst.congr
      have Hne:∀ᵐ t∂volume.restrict (Ioc (0:ℝ) 1),t≠1:=by rw [ae_iff];simp
      filter_upwards [ae_restrict_mem measurableSet_Ioc,Hne] with t ht hne
      exact (if_pos (lt_of_le_of_ne ht.2 hne)).symm
    skip
    apply (HI.sub Hcut).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    change Fr d b t-(if t<1 then w0 d else 0)=R d b t
    rw [R,← Fr_eq d b t ht.1]
  · have HI:IntegrableOn (fun t:ℝ=>Ctail d b*Real.exp (-(Hilbert18BarnesTail.eta d)*t)) (Ioi 1):=
      (integrableOn_exp_mul_Ioi (neg_neg_of_pos (eta_pos d hd hd2)) 1).const_mul _
    apply HI.mono' (R_meas d b).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 1<t at ht
    rw [Real.norm_eq_abs,R,if_neg (not_lt_of_ge ht.le),sub_zero]
    exact F_tail d b t hd hd2 hb ht.le

theorem R_mellin_diff (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(s:ℂ)(hs:-1<s.re):
    DifferentiableAt ℂ (mellin (fun t=>(R d b t:ℂ))) s:=by
  exact mellin_differentiableAt_of_isBigO_rpow_exp (eta_pos d hd hd2) (IntegrableOn.locallyIntegrableOn ((R_integrable d b hd hd2 hb).ofReal)) (R_bigO_top d b hd hd2 hb) (F_near d b) hs

theorem M_diff (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(s:ℂ)(hs:-1<s.re):
    DifferentiableAt ℂ (M d b) s:=by
  have H:∀ n:ℕ,s+1≠-n:=by
    intro n H
    have HH:=congrArg Complex.re H
    simp at HH
    linarith [show 0≤(n:ℝ) by positivity]
  unfold M normalized
  exact ((differentiableAt_id.mul (R_mellin_diff d b hd hd2 hb s hs)).add_const _).div
    ((Complex.differentiableAt_Gamma _ H).comp s (differentiableAt_id.add_const 1)) (Complex.Gamma_ne_zero H)

theorem M_real (d b s:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(hs:2<s):
    M d b (s:ℂ)=E d b (s:ℂ):=by
  rw [E_real d b s hd hd2 hb hs]
  unfold M
  have HE:(fun t:ℝ=>(R d b t:ℂ))=(fun t:ℝ=>(F d b t:ℂ)-((if t<1 then w0 d else 0:ℝ):ℂ)):=by
    funext t
    unfold R
    push_cast
    split_ifs <;> simp
  rw [HE]
  exact normalized_eq_real (F d b) s (w0 d) (by linarith) (F_integrable d b s hd hd2 hb hs)

theorem cleared_identity (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(z:ℂ)(hz:-1<z.re):P z*M d b z=CE d b z:=by
  let U:Set ℂ:={s|-1<s.re}
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hconv:Convex ℝ U:=convex_halfSpace_re_gt (-1)
  have hL:AnalyticOnNhd ℂ (fun z=>P z*M d b z) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    have HP:DifferentiableAt ℂ P s:=by unfold P;fun_prop
    exact (HP.mul (M_diff d b hd hd2 hb s hs)).differentiableWithinAt
  have hR:AnalyticOnNhd ℂ (CE d b) U:=fun w _=>(CE_diff d b hd hd2 hb).analyticAt w
  have h3:(3:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (3:ℂ),P z*M d b z=CE d b z:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(3:ℝ)+1/(n+2)
    have hy (n:ℕ):2<y n:=by
      dsimp [y]
      have H:0<(1:ℝ)/(n+2):=by positivity
      linarith only [H]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← ofReal_ofNat,tendsto_ofReal_iff]
        have H:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
        simpa [y,one_div] using H.const_add (3:ℝ)
      · exact Eventually.of_forall (fun n=>by
          simp only [mem_compl_iff,mem_singleton_iff,y]
          intro h
          have H:=congrArg Complex.re h
          change 3+1/((n:ℝ)+2)=3 at H
          have H':0<(1:ℝ)/(n+2):=by positivity
          linarith only [H,H'])
    · have h1:(y n:ℂ)≠1:=by exact_mod_cast (show y n≠1 by linarith [hy n])
      have h2:(y n:ℂ)≠2:=by exact_mod_cast (ne_of_gt (hy n))
      rw [M_real d b (y n) hd hd2 hb (hy n),CE_eq _ _ _ h1 h2]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hconv.isPreconnected h3 hE hz

theorem M_eq_E (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(z:ℂ)(hz:-1<z.re)(h1:z≠1)(h2:z≠2):
    M d b z=E d b z:=by
  have H:=cleared_identity d b hd hd2 hb z hz
  rw [CE_eq _ _ _ h1 h2] at H
  exact mul_left_cancel₀ (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2)) H

#print axioms R_bigO_top
#print axioms R_integrable
#print axioms R_mellin_diff
#print axioms M_diff
#print axioms M_real
#print axioms cleared_identity
#print axioms M_eq_E
end Hilbert18BarnesContinuation
