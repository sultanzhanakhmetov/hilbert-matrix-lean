import Hilbert18HurwitzSecondKernel
import Hilbert18BarnesZeta
import HilbertMellinNormalizedReal
import HilbertHurwitzMellinAnalytic
open Complex Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace Hilbert18HurwitzSecondMellin
open Hilbert18HurwitzSecondKernel HilbertHurwitzKernel Hilbert18HurwitzExtended Hilbert18BarnesZeta HilbertMellinNormalizedReal HilbertHurwitzDuplication HilbertZetaPoleCleared
set_option maxHeartbeats 900000

noncomputable def N2 (q:ℝ)(s:ℂ):ℂ:=
  (s*(s+1)*mellin (fun t=>(R2 q t:ℂ)) s+(s+1)*(u0 q:ℂ)+s*(u1 q:ℂ))/Gamma (s+2)

theorem R2_bigO_zero(q:ℝ):(fun t:ℝ=>(R2 q t:ℂ)) =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-2:ℝ))):=by
  obtain ⟨C,hC,HC⟩:=Hilbert18HurwitzSecondKernel.near q
  apply IsBigO.of_bound C
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num: (0:ℝ)<1))] with t ht ht'
  change 0<t at ht
  change t<1 at ht'
  rw [neg_neg,Real.rpow_two,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg t)]
  exact HC t ⟨ht,ht'⟩

theorem R2_bigO_top(q:ℝ)(hq:0<q):(fun t:ℝ=>(R2 q t:ℂ)) =O[atTop] (fun t:ℝ=>Real.exp (-(min q 1)*t)):=by
  apply IsBigO.of_bound (2/(1-Real.exp (-1)))
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have HE:R2 q t=R q t:=by unfold R2 R;rw [if_neg (not_lt_of_ge ht),if_neg (not_lt_of_ge ht)]
  rw [HE,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  exact tail q hq t ht

theorem R2_integrable(q:ℝ)(hq:0<q):IntegrableOn (R2 q) (Ioi 0):=by
  have HI:=HilbertHurwitzMellinAnalytic.R_integrable q hq
  have HC:IntegrableOn (fun t:ℝ=>if t<1 then u1 q*t else 0) (Ioi 0):=by
    have E:(fun t:ℝ=>if t<1 then u1 q*t else 0)=(Iio 1).indicator (fun t=>u1 q*t):=by funext t;by_cases h:t<1 <;> simp [h,indicator_of_mem,indicator_of_notMem]
    rw [E,IntegrableOn,integrable_indicator_iff measurableSet_Iio,IntegrableOn,Measure.restrict_restrict measurableSet_Iio,Set.inter_comm,Ioi_inter_Iio]
    exact ((continuous_const.mul continuous_id).integrableOn_Icc).mono_set Ioo_subset_Icc_self
  apply (HI.sub HC).congr
  filter_upwards with t
  change R q t-(if t<1 then u1 q*t else 0)=R2 q t
  unfold R R2 u0
  split_ifs <;> ring

theorem R2_diff(q:ℝ)(hq:0<q)(s:ℂ)(hs:-2<s.re):
    DifferentiableAt ℂ (mellin (fun t=>(R2 q t:ℂ))) s:=
  mellin_differentiableAt_of_isBigO_rpow_exp (lt_min hq (by norm_num))
    (IntegrableOn.locallyIntegrableOn ((R2_integrable q hq).ofReal)) (R2_bigO_top q hq) (R2_bigO_zero q) hs

theorem N2_diff(q:ℝ)(hq:0<q)(s:ℂ)(hs:-2<s.re):DifferentiableAt ℂ (N2 q) s:=by
  have H:∀ n:ℕ,s+2≠-n:=by intro n H;have HH:=congrArg Complex.re H;simp at HH;linarith [Nat.cast_nonneg (α:=ℝ) n]
  unfold N2
  have HD:=R2_diff q hq s hs
  have H1:DifferentiableAt ℂ (fun s:ℂ=>s*(s+1)) s:=by fun_prop
  have H2:DifferentiableAt ℂ (fun s:ℂ=>(s+1)*(u0 q:ℂ)) s:=by fun_prop
  have H3:DifferentiableAt ℂ (fun s:ℂ=>s*(u1 q:ℂ)) s:=by fun_prop
  exact (((H1.mul HD).add H2).add H3).div ((Complex.differentiableAt_Gamma _ H).comp s (differentiableAt_id.add_const 2)) (Complex.Gamma_ne_zero H)

theorem N2_deriv_neg_one(q:ℝ)(hq:0<q):
    deriv (N2 q) (-1) =
      -mellin (fun t=>(R2 q t:ℂ)) (-1)+(u0 q:ℂ)+(1-(Real.eulerMascheroniConstant:ℂ))*(u1 q:ℂ):=by
  have Hm := (R2_diff q hq (-1) (by norm_num)).hasDerivAt
  have Hs:HasDerivAt (fun s:ℂ=>s*(s+1)) (-1) (-1):=by
    simpa using (hasDerivAt_id (-1:ℂ)).mul ((hasDerivAt_id (-1:ℂ)).add_const 1)
  have H1:=Hs.mul Hm
  have HD:= (H1.add (((hasDerivAt_id (-1:ℂ)).add_const 1).mul_const (u0 q:ℂ))).add ((hasDerivAt_id (-1:ℂ)).mul_const (u1 q:ℂ))
  have HG:HasDerivAt Gamma (-(Real.eulerMascheroniConstant:ℂ)) ((fun s:ℂ=>s+2) (-1)):=by convert Complex.hasDerivAt_Gamma_one using 1 <;> norm_num
  have HG2:=HG.comp (-1) ((hasDerivAt_id (-1:ℂ)).add_const 2)
  have H:=HD.div HG2 (by norm_num [Gamma_one])
  change HasDerivAt (N2 q) _ (-1) at H
  rw [H.deriv]
  norm_num [Gamma_one,id]
  ring

#print axioms R2_bigO_zero
#print axioms R2_bigO_top
#print axioms R2_integrable
#print axioms R2_diff
#print axioms N2_diff
#print axioms N2_deriv_neg_one
end Hilbert18HurwitzSecondMellin
