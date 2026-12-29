import HilbertBetaMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertIncompleteBeta
open HilbertBetaMoments
set_option maxHeartbeats 1000000

noncomputable def incBeta (v d : ℂ) (T : ℝ) : ℂ :=
  ∫ x in (0:ℝ)..T, betaWeight v d x

noncomputable def primitive (v d : ℂ) (x : ℝ) : ℂ :=
  (x:ℂ)^v*(1-(x:ℂ))^d

theorem betaWeight_interval (v d : ℂ) (hv : 0<v.re) (T : ℝ) (hT : 0≤T) (hT1 : T<1) :
    IntervalIntegrable (betaWeight v d) volume 0 T := by
  unfold betaWeight
  apply IntervalIntegrable.mul_continuousOn
  · apply intervalIntegral.intervalIntegrable_cpow'
    simp; linarith
  · apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [uIcc_of_le hT] at hx
    exact (continuous_const.sub continuous_ofReal).continuousAt.cpow continuousAt_const
      (by rw [← ofReal_one,← ofReal_sub,ofReal_mem_slitPlane]; linarith [hx.2])

theorem primitive_cont (v d : ℂ) (hv : 0<v.re) (T : ℝ) (hT1 : T<1) :
    ContinuousOn (primitive v d) (Icc 0 T) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  have H1 : ContinuousAt (fun x : ℝ => (x:ℂ)^v) x := by
    exact (continuousAt_cpow_const_of_re_pos (Or.inl (by simpa using hx.1)) hv).comp continuous_ofReal.continuousAt
  have H2 : ContinuousAt (fun x : ℝ => (1-(x:ℂ))^d) x :=
    (continuous_const.sub continuous_ofReal).continuousAt.cpow continuousAt_const
      (by rw [← ofReal_one,← ofReal_sub,ofReal_mem_slitPlane]; linarith [hx.2])
  exact H1.mul H2

theorem primitive_deriv (v d : ℂ) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    HasDerivAt (primitive v d) ((v+d)*betaWeight v (d+1) x-d*betaWeight v d x) x := by
  have Hx : (x:ℂ)≠0 := ofReal_ne_zero.mpr hx.1.ne'
  have Hy : (1-(x:ℂ))≠0 := by rw [← ofReal_one,← ofReal_sub]; exact ofReal_ne_zero.mpr (by linarith [hx.2])
  have U : HasDerivAt (fun y : ℂ => y ^ v) (v * (x : ℂ) ^ (v - 1)) ↑x := by
    have H := @HasDerivAt.cpow_const _ _ _ v (hasDerivAt_id (x : ℂ)) (Or.inl (by rw [id_eq,ofReal_re]; exact hx.1))
    simpa only [id_eq,mul_one] using H
  have V : HasDerivAt (fun y : ℂ => (1-y)^d) (-d*(1-(x:ℂ))^(d-1)) ↑x := by
    have A := @HasDerivAt.cpow_const _ _ _ d (hasDerivAt_id (1-(x:ℂ))) (Or.inl (by rw [id_eq,sub_re,one_re,ofReal_re]; linarith [hx.2]))
    simp only [id_eq,mul_one] at A
    have B : HasDerivAt (fun y : ℂ => 1-y) (-1) ↑x := by
      exact (hasDerivAt_id (x:ℂ)).const_sub 1
    convert HasDerivAt.comp (↑x) A B using 1
    ring
  have H := (U.mul V).comp_ofReal
  have E1 : (x:ℂ)^v=(x:ℂ)^(v-1)*(x:ℂ) := by
    calc _ = (x:ℂ)^(v-1)*(x:ℂ)^(1:ℂ) := by rw [← cpow_add _ _ Hx,sub_add_cancel]
         _ = _ := by rw [cpow_one]
  have E2 : (1-(x:ℂ))^d=(1-(x:ℂ))^(d-1)*(1-(x:ℂ)) := by
    calc _ = (1-(x:ℂ))^(d-1)*(1-(x:ℂ))^(1:ℂ) := by rw [← cpow_add _ _ Hy,sub_add_cancel]
         _ = _ := by rw [cpow_one]
  convert H using 1
  · unfold betaWeight
    rw [add_sub_cancel_right,E1,E2]
    ring

theorem incBeta_recurrence (v d : ℂ) (hv : 0<v.re) (T : ℝ) (hT : 0≤T) (hT1 : T<1) :
    d*incBeta v d T=(v+d)*incBeta v (d+1) T-primitive v d T := by
  have hInt := ((betaWeight_interval v (d+1) hv T hT hT1).const_mul (v+d)).sub
    ((betaWeight_interval v d hv T hT hT1).const_mul d)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (primitive_cont v d hv T hT1)
    (fun x hx => primitive_deriv v d x ⟨hx.1,hx.2.trans hT1⟩) hInt
  have h0 : primitive v d 0=0 := by
    have hV : v≠0 := by intro E; rw [E,zero_re] at hv; exact lt_irrefl _ hv
    simp [primitive,hV]
  rw [h0,sub_zero,intervalIntegral.integral_sub ((betaWeight_interval v (d+1) hv T hT hT1).const_mul _)
    ((betaWeight_interval v d hv T hT hT1).const_mul _),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at H
  unfold incBeta
  linear_combination -H

#print axioms betaWeight_interval
#print axioms primitive_cont
#print axioms primitive_deriv
#print axioms incBeta_recurrence
end HilbertIncompleteBeta
