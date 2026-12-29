import Hilbert18RelativeThreshold
import Hilbert18EigenLipschitz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Filter Set
open scoped Topology
namespace Hilbert18ThresholdLipschitz
open Hilbert18Statement Hilbert18RelativeThreshold Hilbert18EigenLipschitz
set_option maxHeartbeats 1500000

theorem g_monotone_nonneg (ε u v:ℝ) (hε:0<ε) (hε1:ε<1) (hu:0≤u) (huv:u≤v):g ε u≤g ε v := by
  have Hv:0≤v:=hu.trans huv
  have Hc:Real.cosh (Real.pi*u)≤Real.cosh (Real.pi*v):=by
    rw [Real.cosh_le_cosh,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left huv Real.pi_pos.le
  have H:Real.cosh (Real.pi*g ε u)≤Real.cosh (Real.pi*g ε v):=by
    rw [cosh_g ε u hε hε1,cosh_g ε v hε hε1]
    exact div_le_div_of_nonneg_right Hc hε.le
  rw [Real.cosh_le_cosh,abs_of_nonneg (mul_nonneg Real.pi_pos.le (g_pos ε u hε hε1).le),abs_of_nonneg (mul_nonneg Real.pi_pos.le (g_pos ε v hε hε1).le)] at H
  exact (mul_le_mul_iff_of_pos_left Real.pi_pos).mp H

theorem cosh_scaled_deriv (a:ℝ):HasDerivAt (fun t:ℝ=>Real.cosh (Real.pi*t)) (Real.pi*Real.sinh (Real.pi*a)) a:=by
  convert (Real.hasDerivAt_cosh (Real.pi*a)).comp a ((hasDerivAt_id a).const_mul Real.pi) using 1 <;> simp [mul_comm]

theorem cosh_scaled_lower (x y a:ℝ) (ha:0<a) (hx:a≤x) (hxy:x≤y):
    Real.pi*Real.sinh (Real.pi*a)*(y-x)≤Real.cosh (Real.pi*y)-Real.cosh (Real.pi*x) := by
  apply (convex_Icc x y).mul_sub_le_image_sub_of_le_deriv
    (by fun_prop : Continuous (fun t:ℝ=>Real.cosh (Real.pi*t))).continuousOn
    (fun t _=>(cosh_scaled_deriv t).differentiableAt.differentiableWithinAt)
    (C:=Real.pi*Real.sinh (Real.pi*a)) _ x ⟨le_rfl,hxy⟩ y ⟨hxy,le_rfl⟩ hxy
  intro t ht
  rw [(cosh_scaled_deriv t).deriv]
  exact mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr (mul_le_mul_of_nonneg_left (hx.trans (interior_subset ht).1) Real.pi_pos.le)) Real.pi_pos.le

theorem cosh_scaled_upper (u v:ℝ) (hu:0≤u) (huv:u≤v) (hv:v≤1):
    Real.cosh (Real.pi*v)-Real.cosh (Real.pi*u)≤Real.pi^2*Real.cosh Real.pi*v*(v-u) := by
  have Hd(t:ℝ)(ht:t∈Icc u v):HasDerivWithinAt (fun t:ℝ=>Real.cosh (Real.pi*t)) (Real.pi*Real.sinh (Real.pi*t)) (Icc u v) t:=(cosh_scaled_deriv t).hasDerivWithinAt
  have Hn(t:ℝ)(ht:t∈Ico u v):‖Real.pi*Real.sinh (Real.pi*t)‖≤Real.pi^2*Real.cosh Real.pi*v:=by
    have ht0:0≤t:=hu.trans ht.1
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg Real.pi_pos.le (Real.sinh_nonneg_iff.mpr (by positivity)))]
    have H:=sinh_le_mul_cosh (Real.pi*t) (by positivity)
    have H1:Real.cosh (Real.pi*t)≤Real.cosh Real.pi:=by
      rw [Real.cosh_le_cosh,abs_of_nonneg (by positivity),abs_of_pos Real.pi_pos]
      nlinarith [mul_le_mul_of_nonneg_left (ht.2.le.trans hv) Real.pi_pos.le]
    calc
      _ ≤ Real.pi*(Real.pi*t*Real.cosh (Real.pi*t)):=mul_le_mul_of_nonneg_left H Real.pi_pos.le
      _ ≤ Real.pi*(Real.pi*v*Real.cosh Real.pi):=by have hv0:0≤v:=hu.trans huv;gcongr <;> linarith [ht.2.le]
      _ = _:=by ring
  have H:=norm_image_sub_le_of_norm_deriv_le_segment' Hd Hn v ⟨huv,le_rfl⟩
  rw [Real.norm_eq_abs] at H
  exact (le_abs_self _).trans H

theorem g_quadratic_lipschitz (ε:ℝ) (hε:0<ε) (hε1:ε<1):
    ∃ C>0,∀ u v:ℝ,0≤u→u≤v→v≤1→
      0≤g ε v-g ε u ∧ g ε v-g ε u≤C*v*(v-u) := by
  let a:=g ε 0
  let d:=Real.pi*Real.sinh (Real.pi*a)
  have ha:0<a:=g_pos ε 0 hε hε1
  have hd:0<d:=mul_pos Real.pi_pos (Real.sinh_pos_iff.mpr (by positivity))
  refine ⟨Real.pi^2*Real.cosh Real.pi/(ε*d),by positivity,?_⟩
  intro u v hu huv hv
  have Hm:=g_monotone_nonneg ε u v hε hε1 hu huv
  have Ha:=g_monotone_nonneg ε 0 u hε hε1 le_rfl hu
  have HL:=cosh_scaled_lower (g ε u) (g ε v) a ha Ha Hm
  rw [cosh_g ε v hε hε1,cosh_g ε u hε hε1,← sub_div] at HL
  have HU:=cosh_scaled_upper u v hu huv hv
  refine ⟨sub_nonneg.mpr Hm,?_⟩
  have H: d*(g ε v-g ε u)≤(Real.pi^2*Real.cosh Real.pi*v*(v-u))/ε:=HL.trans (div_le_div_of_nonneg_right HU hε.le)
  have HB:g ε v-g ε u≤(Real.pi^2*Real.cosh Real.pi*v*(v-u)/ε)/d := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
  exact HB.trans_eq (by ring)

#print axioms g_monotone_nonneg
#print axioms cosh_scaled_deriv
#print axioms cosh_scaled_lower
#print axioms cosh_scaled_upper
#print axioms g_quadratic_lipschitz
end Hilbert18ThresholdLipschitz
