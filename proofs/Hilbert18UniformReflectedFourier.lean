import Hilbert18UniformContour
import HilbertReflectedTailPhase
import HilbertSubtractedStrip
import HilbertRationalFourier
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18UniformReflectedFourier
open HilbertReflectedPole HilbertReflectedSubtract HilbertSubtractedStrip HilbertStripContour
set_option maxHeartbeats 1000000

open Hilbert18UniformContour HilbertReflectedFourier HilbertReflectedTailPhase
theorem subtracted_fourier_bound_uniform (A b : ℝ) (hA:0≤A) (hb : 0≤b) :
    ∃ C>0, ∀ a∈Icc 0 A,∀ T≥0, ‖∫ x:ℝ, osc T x*subtracted a b (x:ℂ)‖≤
      C*Real.exp (-(5/4)*T) := by
  obtain ⟨C,hC,H⟩ := top_subtracted_uniform A b hA hb
  refine ⟨C*Real.pi,by positivity,?_⟩
  intro a ha T hT
  simp_rw [← twist_real]
  rw [twist_shift a b T hb hT]
  have Hnorm (x:ℝ) : ‖twist a b T (point x (5/4))‖ ≤
    (C*Real.exp (-(5/4)*T))*(1+x^2)⁻¹ := by
    rw [twist_norm,at_im]
    have J := H a ha x
    convert mul_le_mul_of_nonneg_left J (Real.exp_pos (-T*(5/4))).le using 1 <;>
      rw [show -T*(5/4)=-(5/4)*T by ring] <;> ring
  calc
    _ ≤ ∫ x:ℝ,(C*Real.exp (-(5/4)*T))*(1+x^2)⁻¹ :=
      norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ Hnorm)
    _ = _ := by rw [integral_const_mul,integral_univ_inv_one_add_sq];ring

theorem reflected_fourier_bound_uniform (A b : ℝ) (hA:0≤A) (hb : 0≤b) :
    ∃ C>0,∀ a∈Icc 0 A,∀ T≥0, ‖∫ x:ℝ,osc T x*reflected a b (x:ℂ)‖ ≤ C*Real.exp (-T) := by
  obtain ⟨C,hC,H⟩ := subtracted_fourier_bound_uniform A b hA hb
  obtain ⟨M,hM,HM⟩:=residue_uniform A b
  refine ⟨C+2*M*Real.pi,by positivity,?_⟩
  intro a ha T hT
  let R:=residue a b*(2*I)
  have HR:‖R‖≤2*M:=by dsimp [R];rw [norm_mul,norm_mul,norm_I,mul_one];norm_num;linarith [HM a ha]
  have Hsplit (x:ℝ) : osc T x*reflected a b (x:ℂ)=
      osc T x*subtracted a b (x:ℂ)+R*(osc T x/((x:ℂ)^2+1)) := by
    have hi : (x:ℂ)≠I := by intro E;have J := congrArg Complex.im E;norm_num at J
    have hni : (x:ℂ)≠-I := by intro E;have J := congrArg Complex.im E;norm_num at J
    rw [subtracted_eq a b (x:ℂ) hi hni]
    dsimp [R]
    ring
  simp_rw [Hsplit]
  rw [integral_add (subtracted_integrable a b T hb) ((rational_osc_integrable T).const_mul R),
    integral_const_mul]
  have J : (∫ x:ℝ, osc T x/((x:ℂ)^2+1))=((Real.pi*Real.exp (-|T|):ℝ):ℂ) :=
    HilbertRationalFourier.rational_fourier T
  rw [J,abs_of_nonneg hT]
  have HH := H a ha T hT
  calc
    _ ≤ ‖∫ x:ℝ, osc T x*subtracted a b (x:ℂ)‖+‖R*((Real.pi*Real.exp (-T):ℝ):ℂ)‖ := norm_add_le _ _
    _ ≤ C*Real.exp (-(5/4)*T)+‖R‖*(Real.pi*Real.exp (-T)) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact add_le_add_right HH _
    _ ≤ _ := by
      have E : Real.exp (-(5/4)*T)≤Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left E hC.le,mul_le_mul_of_nonneg_right HR (show 0≤Real.pi*Real.exp (-T) by positivity)]

theorem reflected_phase_fourier_uniform (A b : ℝ) (hA:0≤A) (hb : 0≤b) :
    ∃ C>0,∀ a∈Icc 0 A,∀ N X Y : ℝ, 1≤N→N≤X→N≤Y→
      (1+|Real.log X-Real.log Y|)^5*
       ‖∫ x:ℝ,osc (Real.log X+Real.log Y) x*reflected a b (x:ℂ)‖≤C/N^2 := by
  obtain ⟨C,hC,H⟩ := reflected_fourier_bound_uniform A b hA hb
  obtain ⟨D,hD,J⟩ := reflected_phase_weight
  refine ⟨C*D,by positivity,?_⟩
  intro a ha N X Y hn hx hy
  have hT : 0≤Real.log X+Real.log Y := add_nonneg
    (Real.log_nonneg (hn.trans hx)) (Real.log_nonneg (hn.trans hy))
  have HH := H a ha (Real.log X+Real.log Y) hT
  calc
    _ ≤ (1+|Real.log X-Real.log Y|)^5*(C*Real.exp (-(Real.log X+Real.log Y))) :=
      mul_le_mul_of_nonneg_left HH (by positivity)
    _ = C*((1+|Real.log X-Real.log Y|)^5*Real.exp (-(Real.log X+Real.log Y))) := by ring
    _ ≤ C*(D/N^2) := mul_le_mul_of_nonneg_left (J N X Y hn hx hy) hC.le
    _ = _ := by ring


#print axioms subtracted_fourier_bound_uniform
#print axioms reflected_fourier_bound_uniform
#print axioms reflected_phase_fourier_uniform
end Hilbert18UniformReflectedFourier
