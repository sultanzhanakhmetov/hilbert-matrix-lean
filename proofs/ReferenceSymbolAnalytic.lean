import ReferenceSymbolDecay
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

open Filter Set
open scoped Topology ENNReal
namespace ReferenceSymbolAnalytic
open FormalMultilinearSeries PositiveHilbertFactor FourierIdentity GreenSmoothSymbol
set_option maxHeartbeats 1000000

noncomputable def coeff (n : ℕ) : ℝ := Real.pi^(2*n)/((2*n).factorial:ℝ)
noncomputable def C : ℝ→ℝ := ofScalarsSum (E:=ℝ) coeff

theorem coeff_nonneg (n : ℕ) : 0≤coeff n := by unfold coeff; positivity

theorem C_radius : (ofScalars ℝ coeff).radius=⊤ := by
  apply radius_eq_top_of_summable_norm
  intro r
  have H := (Real.hasSum_cosh (Real.pi*Real.sqrt (r:ℝ))).summable
  convert H using 1
  funext n
  rw [ofScalars_norm,Real.norm_eq_abs,abs_of_nonneg (coeff_nonneg n)]
  unfold coeff
  rw [mul_pow,pow_mul (Real.sqrt (r:ℝ)) 2,Real.sq_sqrt (by positivity)]
  ring

theorem C_analytic (y : ℝ) : AnalyticAt ℝ C y := by
  have H := (ofScalars ℝ coeff).hasFPowerSeriesOnBall (by rw [C_radius]; simp)
  apply H.analyticAt_of_mem
  rw [C_radius]
  simp [EMetric.mem_ball]

theorem C_eq (y : ℝ) (hy : 0≤y) : C y=Real.cosh (Real.pi*Real.sqrt y) := by
  rw [C,ofScalars_sum_eq,Real.cosh_eq_tsum]
  apply tsum_congr
  intro n
  rw [smul_eq_mul]
  unfold coeff
  rw [mul_pow,pow_mul (Real.sqrt y) 2,Real.sq_sqrt hy]
  ring

theorem C_pos (y : ℝ) (hy : 0≤y) : 0<C y := by rw [C_eq y hy]; positivity

noncomputable def D (a : ℝ) : ℝ→ℝ := dslope C (a^2)

theorem D_analytic (a y : ℝ) : AnalyticAt ℝ (D a) y := by
  by_cases H : y=a^2
  · subst y
    obtain ⟨p,hp⟩ := C_analytic (a^2)
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  · have HH : AnalyticAt ℝ (fun z => (C z-C (a^2))/(z-a^2)) y :=
      ((C_analytic y).sub analyticAt_const).div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr H)
    apply HH.congr
    filter_upwards [isOpen_ne.mem_nhds H] with z hz
    rw [D,dslope_of_ne _ hz,slope_def_field]

noncomputable def HY (a y : ℝ) : ℝ := (y+1/4)*D a y/C y

theorem HY_analytic (a y : ℝ) (hy : 0≤y) : AnalyticAt ℝ (HY a) y := by
  unfold HY
  exact ((analyticAt_id.add analyticAt_const).mul (D_analytic a y)).div (C_analytic y) (C_pos y hy).ne'

theorem HY_eq (a y : ℝ) (ha : 0<a) (hy : 0≤y) : HY a y=hY a y := by
  have hA : 0≤a^2 := sq_nonneg a
  by_cases E : y=a^2
  · subst y
    have H : ContinuousAt (HY a) (a^2) := (HY_analytic a _ hA).continuousAt
    have H' : ContinuousAt (hY a) (a^2) := (hY_continuous a).continuousAt
    -- use the punctured equality, derived by direct cancellation.
    have EQ : HY a =ᶠ[𝓝[≠] (a^2)] hY a := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (sq_pos_of_pos ha))] with y hyne hypos
      have hyne' : y≠a^2 := hyne
      have Hy : 0≤y := le_of_lt hypos
      have HH := hY_identity a y Hy
      unfold HY D
      rw [dslope_of_ne _ hyne',slope_def_field,C_eq y Hy,C_eq _ hA,Real.sqrt_sq_eq_abs,abs_of_pos ha]
      have hc := (Real.cosh_pos (Real.pi*Real.sqrt y)).ne'
      field_simp [hc,show y+1/4≠0 by positivity,sub_ne_zero.mpr hyne'] at HH ⊢
      nlinarith only [HH]
    exact tendsto_nhds_unique (H.tendsto.mono_left nhdsWithin_le_nhds) ((H'.tendsto.mono_left nhdsWithin_le_nhds).congr' EQ.symm)
  · have HH := hY_identity a y hy
    unfold HY D
    rw [dslope_of_ne _ E,slope_def_field,C_eq y hy,C_eq _ hA,Real.sqrt_sq_eq_abs,abs_of_pos ha]
    have hc := (Real.cosh_pos (Real.pi*Real.sqrt y)).ne'
    field_simp [hc,show y+1/4≠0 by positivity,sub_ne_zero.mpr E] at HH ⊢
    nlinarith only [HH]

noncomputable def yOf (u : ℝ) : ℝ := u⁻¹-1/4
noncomputable def U (a u : ℝ) : ℝ := if u≤0 then 0 else Real.log (HY a (yOf u))

theorem U_zero (a : ℝ) : U a 0=0 := by simp [U]

theorem yOf_nonneg (u : ℝ) (hu : 0<u) (hu4 : u≤4) : 0≤yOf u := by
  unfold yOf
  rw [sub_nonneg,← one_div,le_div_iff₀ hu]
  linarith

theorem U_analytic (a u : ℝ) (ha : 0<a) (hu : 0<u) (hu4 : u≤4) : AnalyticAt ℝ (U a) u := by
  have HYpos : 0<HY a (yOf u) := by
    rw [HY_eq a _ ha (yOf_nonneg u hu hu4)]
    exact hX_pos _ _
  have H := (HY_analytic a (yOf u) (yOf_nonneg u hu hu4)).comp (show AnalyticAt ℝ yOf u by
    unfold yOf
    exact (analyticAt_id.inv hu.ne').sub analyticAt_const)
  have HL := H.log HYpos
  apply HL.congr
  filter_upwards [Ioi_mem_nhds hu] with z hz
  simp only [U,if_neg (not_le_of_gt (show 0<z from hz)),Function.comp_apply]

theorem U_res (a x : ℝ) (ha : 0<a) : U a (res x)=f a x := by
  unfold U
  rw [if_neg (not_le_of_gt (res_pos x))]
  have H : yOf (res x)=x^2 := by unfold yOf res; rw [inv_inv]; ring
  rw [H,HY_eq _ _ ha (sq_nonneg x)]
  unfold hY
  rw [Real.sqrt_sq_eq_abs]
  by_cases hx : 0≤x
  · rw [abs_of_nonneg hx]
    rfl
  · rw [abs_of_neg (lt_of_not_ge hx)]
    exact f_even a x

#print axioms C_radius
#print axioms C_analytic
#print axioms HY_eq
#print axioms U_analytic
#print axioms U_res
end ReferenceSymbolAnalytic
