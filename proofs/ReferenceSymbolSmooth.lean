import ReferenceFlatTail
import GreenTraceLemma

open Filter Set
open scoped Topology
namespace ReferenceSymbolSmooth
open ReferenceSymbolAnalytic ReferenceFlatTail PositiveHilbertFactor GreenSmoothSymbol FourierIdentity
set_option maxHeartbeats 1000000

noncomputable def tail (a u : ℝ) : ℝ :=
  Real.log ((1-Real.cosh (Real.pi*a)*(2*E u/(1+E u^2)))/(1-(a^2+1/4)*u))

theorem tail_zero (a : ℝ) : tail a 0=0 := by simp [tail,E_zero]

theorem tail_smoothAt (a : ℝ) : ContDiffAt ℝ 3 (tail a) 0 := by
  have HE : ContDiffAt ℝ 3 E 0 := E_smooth.contDiffAt (Iio_mem_nhds (by norm_num))
  have H1 : ContDiffAt ℝ 3 (fun u => 2*E u/(1+E u^2)) 0 :=
    (contDiffAt_const.mul HE).div (contDiffAt_const.add (HE.pow 2)) (by simp [E_zero])
  have H2 : ContDiffAt ℝ 3 (fun u => 1-Real.cosh (Real.pi*a)*(2*E u/(1+E u^2))) 0 :=
    contDiffAt_const.sub (contDiffAt_const.mul H1)
  have H3 : ContDiffAt ℝ 3 (fun u => 1-(a^2+1/4)*u) 0 := by fun_prop
  have H4 := H2.div H3 (by norm_num)
  exact H4.log (by simp [E_zero])

theorem sech_exp (u : ℝ) (hu : 0<u) : 2*E u/(1+E u^2)=(Real.cosh (Real.pi*z u))⁻¹ := by
  rw [E_eq u hu,Real.cosh_eq,show -Real.pi*z u=-(Real.pi*z u) by ring,Real.exp_neg]
  have Hp := (Real.exp_pos (Real.pi*z u)).ne'
  field_simp [Hp]
  <;> ring

theorem U_tail (a u : ℝ) (ha : 0<a) (hu : 0<u) (hu1 : u<1)
    (hd : 1-(a^2+1/4)*u≠0) : U a u=tail a u := by
  unfold U tail
  rw [if_neg (not_le_of_gt hu),HY_eq a _ ha (yOf_nonneg u hu (by linarith)),sech_exp u hu]
  have HH := hY_identity a (yOf u) (yOf_nonneg u hu (by linarith))
  have E : 1/(yOf u+1/4)=u := by unfold yOf; rw [sub_add_cancel,one_div,inv_inv]
  rw [E] at HH
  apply congrArg Real.log
  rw [eq_div_iff hd]
  unfold z
  simpa only [div_eq_mul_inv] using HH

theorem U_smooth (a : ℝ) (ha : 0<a) : ContDiffOn ℝ 3 (U a) (Icc 0 4) := by
  intro u hu
  have h0 : 0≤u := hu.1
  rcases eq_or_lt_of_le h0 with hu0|hu0
  · subst u
    apply (tail_smoothAt a).contDiffWithinAt.congr_of_eventuallyEq
    · have Hden : ContinuousAt (fun u : ℝ => 1-(a^2+1/4)*u) 0 := by fun_prop
      have HH := Hden.eventually_ne (by norm_num : 1-(a^2+1/4)*0≠0)
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
        HH.filter_mono nhdsWithin_le_nhds] with z hz hz1 hz2
      rcases eq_or_lt_of_le hz.1 with h | h
      · rw [← h,U_zero,tail_zero]
      · exact U_tail a z ha h hz1 hz2
    · rw [U_zero,tail_zero]
  · exact (U_analytic a u ha hu0 hu.2).contDiffAt.contDiffWithinAt

#print axioms sech_exp
#print axioms U_tail
#print axioms U_smooth
end ReferenceSymbolSmooth
