import HilbertMidpointGeometry
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertMidpointLocalError
open HilbertMidpointGeometry
set_option maxHeartbeats 1000000

theorem affine_integral (L R c v d : ℝ) :
    (∫ z:ℝ in L..R, v+d*(z-c))=(R-L)*v+d*(R-L)*((L+R)/2-c) := by
  have I : IntervalIntegrable (fun _ : ℝ=>v) volume L R := continuous_const.intervalIntegrable _ _
  have J : IntervalIntegrable (fun z:ℝ=>d*(z-c)) volume L R := (by fun_prop : Continuous (fun z:ℝ=>d*(z-c))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add I J,intervalIntegral.integral_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f:=fun x:ℝ=>x) (g:=fun _ : ℝ=>c) (continuous_id.intervalIntegrable L R) (continuous_const.intervalIntegrable L R),
    integral_id,intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem affine_remainder (f : ℝ→ℝ) (L R c v d ε : ℝ) (hLR : L≤R)
    (hf : ContinuousOn f (Icc L R))
    (H : ∀ z∈Icc L R, |f z-(v+d*(z-c))|≤ε) :
    |(∫ z:ℝ in L..R,f z)-((R-L)*v+d*(R-L)*((L+R)/2-c))|≤ε*(R-L) := by
  have Hf : IntervalIntegrable f volume L R := hf.intervalIntegrable_of_Icc hLR
  have Hg : IntervalIntegrable (fun z:ℝ=>v+d*(z-c)) volume L R :=
    (by fun_prop : Continuous (fun z:ℝ=>v+d*(z-c))).intervalIntegrable _ _
  rw [← affine_integral L R c v d,← intervalIntegral.integral_sub Hf Hg,← Real.norm_eq_abs]
  have K := intervalIntegral.norm_integral_le_of_norm_le_const (a:=L) (b:=R)
    (f:=fun z:ℝ=>f z-(v+d*(z-c))) (C:=ε) (fun z hz=>by
      rw [uIoc_of_le hLR] at hz
      rw [Real.norm_eq_abs]
      exact H z ⟨hz.1.le,hz.2⟩)
  simpa [abs_of_nonneg (sub_nonneg.mpr hLR)] using K

theorem smooth_cell_error (N X v d M2 : ℝ) (hN : 0<N) (hX : 1≤X) (hM : 0≤M2)
    (f : ℝ→ℝ) (hf : ContinuousOn f (Icc (lo N X) (hi N X)))
    (H : ∀ z∈Icc (lo N X) (hi N X), |f z-(v+d*(z-node N X))|≤M2*(z-node N X)^2) :
    |(∫ z:ℝ in lo N X..hi N X,f z)-v/X|≤(|v|+2*|d|+2*M2)/X^3 := by
  let L:=lo N X
  let R:=hi N X
  let c:=node N X
  have hx : 0<X := by linarith
  have hw := width_bound N X hN hX
  have hLR : L≤R := sub_nonneg.mp hw.1
  have Hgeo := geometry N X hN hX
  have Hgeo2 : |(L+R)/2-c|≤1/X^2 := by
    rw [add_comm L R]
    exact Hgeo.2
  have Hpoint (z:ℝ) (hz:z∈Icc L R) : |f z-(v+d*(z-c))|≤M2/X^2 := by
    have J := H z hz
    have K := pow_le_pow_left₀ (abs_nonneg (z-c)) (node_distance N X z hN hX hz) 2
    rw [sq_abs,div_pow,one_pow] at K
    exact J.trans ((mul_le_mul_of_nonneg_left K hM).trans_eq (by ring))
  have H1 := affine_remainder f L R c v d (M2/X^2) hLR hf Hpoint
  let Q := (∫ z:ℝ in L..R,f z)-((R-L)*v+d*(R-L)*((L+R)/2-c))
  have E : (∫ z:ℝ in L..R,f z)-v/X=
      Q+(R-L-1/X)*v+d*(R-L)*((L+R)/2-c) := by dsimp [Q];ring
  change |(∫ z:ℝ in L..R,f z)-v/X|≤_
  rw [E]
  calc
    _ ≤ |Q|+|(R-L-1/X)*v|+|d*(R-L)*((L+R)/2-c)| :=
      (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
    _ ≤ (M2/X^2)*(R-L)+(1/X^3)*|v|+(|d| *(2/X))*(1/X^2) := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hw.1]
      exact add_le_add (add_le_add H1 (mul_le_mul_of_nonneg_right Hgeo.1 (abs_nonneg _)))
        (mul_le_mul (mul_le_mul_of_nonneg_left hw.2 (abs_nonneg _)) Hgeo2 (abs_nonneg _) (by positivity))
    _ ≤ (M2/X^2)*(2/X)+(1/X^3)*|v|+(|d| *(2/X))*(1/X^2) := by
      gcongr
      exact hw.2
    _ = _ := by ring

theorem cusp_cell_error (N X v M : ℝ) (hN : 0<N) (hX : 1≤X) (hM : 0≤M)
    (f : ℝ→ℝ) (hf : ContinuousOn f (Icc (lo N X) (hi N X)))
    (H : ∀ z∈Icc (lo N X) (hi N X), |f z-v|≤M*|z-node N X|) :
    |(∫ z:ℝ in lo N X..hi N X,f z)-v/X|≤|v|/X^3+2*M/X^2 := by
  have hXp : 0<X := by linarith
  have hw := width_bound N X hN hX
  have hLR := sub_nonneg.mp hw.1
  have Hpoint (z:ℝ) (hz:z∈Icc (lo N X) (hi N X)) : |f z-(v+0*(z-node N X))|≤M/X := by
    simp only [zero_mul,add_zero]
    exact (H z hz).trans ((mul_le_mul_of_nonneg_left (node_distance N X z hN hX hz) hM).trans_eq (by ring))
  have H1 := affine_remainder f (lo N X) (hi N X) (node N X) v 0 (M/X) hLR hf Hpoint
  simp only [zero_mul,add_zero] at H1
  rw [show (∫ z:ℝ in lo N X..hi N X,f z)-v/X=
    ((∫ z:ℝ in lo N X..hi N X,f z)-(hi N X-lo N X)*v)+(hi N X-lo N X-1/X)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have Hgeo := (geometry N X hN hX).1
  calc
    _ ≤ M/X*(hi N X-lo N X)+(1/X^3)*|v| := add_le_add H1 (mul_le_mul_of_nonneg_right Hgeo (abs_nonneg _))
    _ ≤ M/X*(2/X)+(1/X^3)*|v| := add_le_add_right (mul_le_mul_of_nonneg_left hw.2 (by positivity)) _
    _ = _ := by ring

#print axioms smooth_cell_error
#print axioms cusp_cell_error
end HilbertMidpointLocalError
