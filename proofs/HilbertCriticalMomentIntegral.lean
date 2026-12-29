import HilbertCriticalConstants
import HilbertHalflineFTC
open Filter Set MeasureTheory
open scoped Topology
namespace HilbertCriticalMomentIntegral
open HilbertStatement
set_option maxHeartbeats 1500000
noncomputable def z (t:ℝ):ℝ:=Real.exp (-t/2)
noncomputable def primitive (t:ℝ):ℝ:=2*z t-2*Real.log (1+z t)-Real.log (1+z t^2)
noncomputable def P (t:ℝ):ℝ:=(z t)^3*(1-z t)/((1+z t)*(1+z t^2))

theorem z_deriv (t:ℝ):HasDerivAt z (-z t/2) t:=by
  unfold z
  convert ((Real.hasDerivAt_exp (-t/2)).comp t (((hasDerivAt_id t).neg).div_const 2)) using 1 <;> ring

theorem P_eq (t:ℝ) (ht:0<t):t*v 0 t=P t := by
  have hz:0<z t:=Real.exp_pos _
  have hz1:z t<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have E1:Real.exp (-3*t/2)=(z t)^3:=by
    unfold z
    rw [← Real.exp_nat_mul];norm_num;congr 1;ring
  have E2:Real.exp (-t)=(z t)^2:=by
    unfold z
    rw [← Real.exp_nat_mul];norm_num;congr 1;ring
  have E4:Real.exp (2*t)=((z t)^4)⁻¹:=by
    unfold z
    rw [← Real.exp_nat_mul,← Real.exp_neg];norm_num;congr 1;ring
  unfold v P
  rw [if_neg ht.ne',abs_of_pos ht]
  dsimp only
  rw [zero_mul,Real.cos_zero,mul_one,E1,E2,E4]
  have h2:0<1-z t^2:=by nlinarith [mul_pos hz (sub_pos.mpr hz1)]
  have h4:0<1-z t^4:=by have H:z t ^ 4 < (1:ℝ)^4:=pow_lt_pow_left₀ hz1 hz.le (by norm_num);norm_num at H;linarith
  have h4':0<(z t^4)⁻¹-1:=by
    apply sub_pos.mpr
    exact (one_lt_inv₀ (by positivity)).2 (by linarith)
  field_simp [ht.ne',h2.ne',h4'.ne',hz.ne']
  <;> ring

theorem primitive_deriv (t:ℝ):HasDerivAt primitive (P t) t:=by
  have H:=z_deriv t
  have h1:0<1+z t:=by unfold z;positivity
  have h2:0<1+z t^2:=by positivity
  have H1:HasDerivAt (fun t=>Real.log (1+z t)) ((-z t/2)/(1+z t)) t:=
    ((H.const_add 1).log h1.ne')
  have H2:HasDerivAt (fun t=>Real.log (1+z t^2)) ((2*z t*(-z t/2))/(1+z t^2)) t:=by
    convert ((H.pow 2).const_add 1 |>.log h2.ne') using 1 <;> simp [Pi.pow_apply] <;> ring
  have Hd:=((H.const_mul 2).sub (H1.const_mul 2)).sub H2
  convert Hd using 1
  unfold P
  field_simp [h1.ne',h2.ne']
  <;> ring

theorem primitive_zero : primitive 0=2-3*Real.log 2:=by
  unfold primitive z
  norm_num
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 0):=by
  have Hz : Tendsto z atTop (𝓝 0) := by
    unfold z
    exact Real.tendsto_exp_atBot.comp (by
      have H:=tendsto_id.const_mul_atTop_of_neg (show (-1/2:ℝ)<0 by norm_num)
      simpa only [id_eq,show ∀ t:ℝ,(-1/2)*t= -t/2 by intro t;ring] using H)
  have H1:Tendsto (fun t=>Real.log (1+z t)) atTop (𝓝 (Real.log (1+0))) :=
    (Real.continuousAt_log (by norm_num:1+0≠(0:ℝ))).tendsto.comp (tendsto_const_nhds.add Hz)
  have H2:Tendsto (fun t=>Real.log (1+z t^2)) atTop (𝓝 (Real.log (1+0^2))) :=
    (Real.continuousAt_log (by norm_num:1+0^2≠(0:ℝ))).tendsto.comp (tendsto_const_nhds.add (Hz.pow 2))
  unfold primitive
  simpa using ((Hz.const_mul 2).sub (H1.const_mul 2)).sub H2

theorem moment_integral : (∫ t in Ioi (0:ℝ),t*v 0 t)=3*Real.log 2-2 := by
  have HP (t:ℝ) (ht:0<t):0≤P t:=by
    have hz:z t≤1:=Real.exp_le_one_iff.mpr (by linarith)
    unfold P
    exact div_nonneg (mul_nonneg (pow_nonneg (Real.exp_nonneg _) _) (sub_nonneg.mpr hz)) (by unfold z;positivity)
  have H := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (a:=0) (fun t ht=>primitive_deriv t) HP primitive_limit
  rw [primitive_zero] at H
  calc
    _ = ∫ t in Ioi (0:ℝ),P t:=setIntegral_congr_fun measurableSet_Ioi (fun t ht=>P_eq t ht)
    _ = _:=by linarith

#print axioms P_eq
#print axioms primitive_deriv
#print axioms primitive_zero
#print axioms primitive_limit
#print axioms moment_integral
end HilbertCriticalMomentIntegral
