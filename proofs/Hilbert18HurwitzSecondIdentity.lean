import Hilbert18HurwitzSecondMellin
import HilbertMellinIntegrableGeometric
import HilbertHurwitzMellinSeries
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18HurwitzSecondIdentity
open Hilbert18HurwitzSecondMellin Hilbert18HurwitzSecondKernel Hilbert18HurwitzExtended Hilbert18BarnesZeta HilbertHurwitzKernel HilbertMellinIntegrableGeometric HilbertMellinNormalizedReal HilbertHurwitzDuplication
set_option maxHeartbeats 900000

theorem N2_real(q s:ℝ)(hq:0<q)(hs:1<s):N2 q (s:ℂ)=Z q (s:ℂ)-riemannZeta (s:ℂ):=by
  have HI(p:ℝ)(hp:0<p):IntegrableOn (fun t=>t^(s-1)*G p t) (Ioi 0):=G_integrable p s hp hs
  have HF:IntegrableOn (fun t=>t^(s-1)*F q t) (Ioi 0):=by
    have E:(fun t=>t^(s-1)*F q t)=(fun t=>t^(s-1)*G q t-t^(s-1)*G 1 t):=by funext t;unfold F G;rw [neg_one_mul];ring
    rw [E]
    exact (HI q hq).sub (HI 1 (by norm_num))
  have Hcut0:=cutoff_integrable s (u0 q) (by linarith)
  have Hcut1:=cutoff_integrable (s+1) (u1 q) (by linarith)
  have E1:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)),t^(s-1)*R2 q t=
      t^(s-1)*F q t-t^(s-1)*(if t<1 then u0 q else 0)-t^((s+1)-1)*(if t<1 then u1 q else 0):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold R2
    have E:t^(s-1)*t=t^((s+1)-1):=by
      calc
        t^(s-1)*t=t^(s-1)*t^(1:ℝ):=by rw [Real.rpow_one]
        _=t^((s-1)+1):=(Real.rpow_add ht _ _).symm
        _=t^((s+1)-1):=by congr 1;ring
    split_ifs
    · rw [← E];ring
    · ring
  have HI2:(∫ t in Ioi (0:ℝ),t^(s-1)*R2 q t)=(∫ t in Ioi (0:ℝ),t^(s-1)*F q t)-u0 q/s-u1 q/(s+1):=by
    have Hsub:IntegrableOn (fun t=>t^(s-1)*F q t-t^(s-1)*(if t<1 then u0 q else 0)) (Ioi 0):=HF.sub Hcut0
    rw [integral_congr_ae E1,integral_sub Hsub Hcut1,integral_sub HF Hcut0,cutoff_integral s (u0 q) (by linarith),cutoff_integral (s+1) (u1 q) (by linarith)]
  have HFI:(∫ t in Ioi (0:ℝ),t^(s-1)*F q t)=(rS q s-rS 1 s)*Real.Gamma s:=by
    have E:(fun t=>t^(s-1)*F q t)=(fun t=>t^(s-1)*G q t-t^(s-1)*G 1 t):=by funext t;unfold F G;rw [neg_one_mul];ring
    rw [E,integral_sub (HI q hq) (HI 1 (by norm_num))]
    unfold G rS
    rw [HilbertHurwitzMellinSeries.series_integral q s hq hs,HilbertHurwitzMellinSeries.series_integral 1 s (by norm_num) hs]
    ring
  rw [N2,mellin_real,HI2,HFI,show (s:ℂ)+2=(s:ℂ)+1+1 by ring,
    Complex.Gamma_add_one _ (by exact_mod_cast (show s+1≠0 by linarith)),Complex.Gamma_add_one _ (by exact_mod_cast (show s≠0 by linarith)),Complex.Gamma_ofReal]
  rw [Z_series_real q s hq hs,← HilbertZetaPoleCleared.param_one,← rS_eq 1 s (by norm_num) (by norm_num) hs]
  push_cast
  have Hplus:(1:ℂ)+(s:ℂ)≠0:=by exact_mod_cast (show 1+s≠0 by linarith)
  field_simp [Hplus,ofReal_ne_zero.mpr (show s≠0 by linarith),ofReal_ne_zero.mpr (show s+1≠0 by linarith),ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith:0<s)).ne']
  <;> ring
  <;> field_simp [Hplus] <;> ring

theorem N2_identity (q:ℝ)(hq:0<q)(s:ℂ)(hs:-2<s.re)(h1:s≠1):
    N2 q s=Z q s-riemannZeta s:=by
  let U:Set ℂ:={s|-2<s.re}
  let CZ:=fun s:ℂ=>Zc q s-Zc 1 s
  have hU:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hconv:Convex ℝ U:=convex_halfSpace_re_gt (-2)
  have hL:AnalyticOnNhd ℂ (fun s=>(s-1)*N2 q s) U:=by
    apply (Complex.analyticOnNhd_iff_differentiableOn hU).mpr
    intro s hs
    exact ((differentiableAt_id.sub_const 1).mul (N2_diff q hq s hs)).differentiableWithinAt
  have hR:AnalyticOnNhd ℂ CZ U:=fun s _=>((Zc_diff q hq).sub (Zc_diff 1 (by norm_num))).analyticAt s
  have h3:(3:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (3:ℂ),(z-1)*N2 q z=CZ z:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(3:ℝ)+1/(n+2)
    have hy(n:ℕ):1<y n:=by
      dsimp [y]
      have H:0<(1:ℝ)/(n+2):=by positivity
      linarith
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
          linarith)
    · have h1:(y n:ℂ)≠1:=by exact_mod_cast (ne_of_gt (hy n))
      rw [N2_real q (y n) hq (hy n)]
      dsimp [CZ]
      rw [Zc_eq _ _ h1,Zc_eq _ _ h1,Z_base 1 (by norm_num) (by norm_num),HilbertZetaPoleCleared.param_one]
      ring
  have H:=hL.eqOn_of_preconnected_of_frequently_eq hR hconv.isPreconnected h3 hE hs
  dsimp [CZ] at H
  rw [Zc_eq _ _ h1,Zc_eq _ _ h1,Z_base 1 (by norm_num) (by norm_num),HilbertZetaPoleCleared.param_one,← mul_sub] at H
  exact mul_left_cancel₀ (sub_ne_zero.mpr h1) H

#print axioms N2_real
#print axioms N2_identity
end Hilbert18HurwitzSecondIdentity
