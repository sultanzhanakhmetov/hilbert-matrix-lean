import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.Compact

open Set Filter
open scoped Topology
namespace PositiveHilbertFactor

noncomputable def c : ℝ := Real.pi/2
noncomputable def sd (t : ℝ) : ℝ := if t=0 then c else Real.sinh (c*t)/t

theorem c_pos : 0<c := by unfold c; positivity

theorem sd_mul (t : ℝ) : sd t*t=Real.sinh (c*t) := by
  by_cases ht : t=0
  · simp [sd,ht]
  · rw [sd,if_neg ht,div_mul_cancel₀ _ ht]

theorem sd_pos (t : ℝ) : 0<sd t := by
  by_cases ht : t=0
  · simpa [sd,ht] using c_pos
  · rw [sd,if_neg ht]
    rcases lt_or_gt_of_ne ht with h | h
    · exact div_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg c_pos h)) h
    · exact div_pos (Real.sinh_pos_iff.mpr (mul_pos c_pos h)) h

theorem sd_continuous : Continuous sd := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t=0
  · subst t
    rw [continuousAt_iff_punctured_nhds]
    have H := (Real.hasDerivAt_sinh (c*0)).comp 0 ((hasDerivAt_id (0:ℝ)).const_mul c)
    have Hd : HasDerivAt (fun t : ℝ => Real.sinh (c*t)) c 0 := by simpa using H
    have Ht := Hd.tendsto_slope_zero
    rw [show sd 0=c by simp [sd]]
    apply Ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : t≠0 := ht
    simp [sd,ht',div_eq_mul_inv,mul_comm]
  · have H : ContinuousAt (fun t : ℝ => Real.sinh (c*t)/t) t :=
      (by fun_prop : ContinuousAt (fun t : ℝ => Real.sinh (c*t)) t).div continuousAt_id ht
    apply H.congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ht] with x hx
    rw [sd,if_neg hx]

noncomputable def hX (a x : ℝ) : ℝ :=
  2*(x^2+1/4)*sd (x+a)*sd (x-a)/Real.cosh (Real.pi*x)

theorem hX_pos (a x : ℝ) : 0<hX a x := by
  unfold hX
  exact div_pos (mul_pos (mul_pos (mul_pos (by norm_num) (by positivity)) (sd_pos _)) (sd_pos _)) (Real.cosh_pos _)

theorem hX_continuous (a : ℝ) : Continuous (hX a) := by
  unfold hX
  exact (((by fun_prop : Continuous (fun x : ℝ => 2*(x^2+1/4))).mul
      (sd_continuous.comp (by fun_prop))).mul
      (sd_continuous.comp (by fun_prop))).div (by fun_prop) (fun x => (Real.cosh_pos _).ne')

theorem cosh_difference (a x : ℝ) :
    Real.cosh (Real.pi*x)-Real.cosh (Real.pi*a) =
      2*Real.sinh (c*(x+a))*Real.sinh (c*(x-a)) := by
  have H1 : Real.pi*x=c*(x+a)+c*(x-a) := by unfold c; ring
  have H2 : Real.pi*a=c*(x+a)-c*(x-a) := by unfold c; ring
  rw [H1,H2,Real.cosh_add,Real.cosh_sub]
  ring

theorem hX_identity (a x : ℝ) :
    hX a x*(x^2-a^2)/(x^2+1/4) = 1-Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x) := by
  have hp : x^2+1/4≠0 := by positivity
  have hc := (Real.cosh_pos (Real.pi*x)).ne'
  unfold hX
  field_simp [hp,hc]
  rw [show x^2-a^2=(x+a)*(x-a) by ring,show x*Real.pi=Real.pi*x by ring,show a*Real.pi=Real.pi*a by ring,cosh_difference]
  rw [← sd_mul (x+a),← sd_mul (x-a)]
  ring

theorem hX_limit (a : ℝ) : Tendsto (hX a) atTop (𝓝 1) := by
  have hExp : Tendsto (fun x : ℝ => Real.exp (Real.pi*x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have hc : Tendsto (fun x : ℝ => Real.cosh (Real.pi*x)) atTop atTop := by
    apply tendsto_atTop_mono (fun x => ?_) (hExp.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi*x))]
  have hcInv := tendsto_inv_atTop_zero.comp hc
  have hg : Tendsto (fun x : ℝ => 1-Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:= (1:ℝ))).sub
      ((tendsto_const_nhds (x:=Real.cosh (Real.pi*a))).mul hcInv)
  have hp : Tendsto (fun x : ℝ => x^2) atTop atTop := by
    simpa [pow_two] using tendsto_id.atTop_mul_atTop₀ tendsto_id
  have hd : Tendsto (fun x : ℝ => x^2-a^2) atTop atTop := by simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-(a^2)) hp
  have hr : Tendsto (fun x : ℝ => 1+(a^2+1/4)/(x^2-a^2)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x:= (1:ℝ))).add
      ((tendsto_const_nhds (x:=a^2+1/4)).mul (tendsto_inv_atTop_zero.comp hd))
  have H := hg.mul hr
  simp only [mul_one] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (|a|+1)] with x hx
  have hxd : x^2-a^2≠0 := by nlinarith [sq_abs a,abs_nonneg a]
  have hxp : x^2+1/4≠0 := by positivity
  have E := hX_identity a x
  rw [← E]
  field_simp [hxd,hxp]
  <;> ring

theorem hX_bounds (a : ℝ) : ∃ l u : ℝ, 0<l ∧ ∀ x : ℝ, 0≤x → l≤hX a x ∧ hX a x≤u := by
  have H := (tendsto_order.1 (hX_limit a)).1 (1/2:ℝ) (by norm_num)
  have H' := (tendsto_order.1 (hX_limit a)).2 (2:ℝ) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (H.and H')
  let M : ℝ := max N 1
  have hM : 0≤M := (by norm_num : (0:ℝ)≤1).trans (le_max_right _ _)
  obtain ⟨xmin,hxmin,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hM) (hX_continuous a).continuousOn
  obtain ⟨xmax,hxmax,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hM) (hX_continuous a).continuousOn
  refine ⟨min (hX a xmin) (1/2),max (hX a xmax) 2,lt_min (hX_pos _ _) (by norm_num),?_⟩
  intro x hx
  by_cases hxm : x≤M
  · have hmem : x∈Icc 0 M := ⟨hx,hxm⟩
    exact ⟨(min_le_left _ _).trans (hmin hmem),(hmax hmem).trans (le_max_left _ _)⟩
  · have h := hN x ((le_max_left N 1).trans (le_of_not_ge hxm))
    exact ⟨(min_le_right _ _).trans h.1.le,h.2.le.trans (le_max_right _ _)⟩

noncomputable def hY (a y : ℝ) : ℝ := hX a (Real.sqrt y)

theorem hY_continuous (a : ℝ) : Continuous (hY a) := (hX_continuous a).comp Real.continuous_sqrt

theorem hY_bounds (a : ℝ) : ∃ l u : ℝ, 0<l ∧ ∀ y : ℝ, l≤hY a y ∧ hY a y≤u := by
  obtain ⟨l,u,hl,H⟩ := hX_bounds a
  exact ⟨l,u,hl,fun y => H _ (Real.sqrt_nonneg _)⟩

theorem hY_identity (a y : ℝ) (hy : 0≤y) :
    hY a y*(1-(a^2+1/4)*(1/(y+1/4))) =
      1-Real.cosh (Real.pi*a)/Real.cosh (Real.pi*Real.sqrt y) := by
  have H := hX_identity a (Real.sqrt y)
  rw [Real.sq_sqrt hy] at H
  unfold hY
  rw [← H]
  field_simp [show y+1/4≠0 by positivity]
  <;> ring

#print axioms sd_continuous
#print axioms hX_limit
#print axioms hY_bounds
#print axioms hY_identity
end PositiveHilbertFactor
