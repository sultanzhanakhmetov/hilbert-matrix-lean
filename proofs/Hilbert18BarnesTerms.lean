import Hilbert18BarnesKernel
import HilbertClosedConstantMellinTerms
open Filter Set MeasureTheory Finset
open scoped BigOperators
namespace Hilbert18BarnesTerms
open Hilbert18BarnesKernel HilbertClosedConstantMellinTerms HilbertMellinIntegrableGeometric HilbertMellinScaleReal
set_option maxHeartbeats 1500000

noncomputable def terms (d b:ℝ) : Fin 26 → ℝ×ℝ :=
 ![(3/2,1),(3,2),(3/2,3),
   (-2,1/2+d),(-2,5/2-d),(-2,3/2+d),(-2,7/2-d),
   (1/2,2*d),(1,2),(1/2,4-2*d),
   (1,b+1/2),(1,b+3/2),(1,b+3/2),(1,b+5/2),
   (-1,1/2),(-1,3/2),(-1,3/2),(-1,5/2),
   (-1,b+d),(-1,b+2-d),(-1,b+1+d),(-1,b+3-d),
   (1,d),(1,2-d),(1,1+d),(1,3-d)]

theorem exponents_pos (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(i:Fin 26):
    0<(terms d b i).2 := by fin_cases i <;> simp [terms] <;> linarith

theorem coefficients_cancel (d b:ℝ):∑ i:Fin 26,(terms d b i).1=0 := by
  simp [Fin.sum_univ_succ,terms] <;> norm_num

theorem moments_cancel (d b:ℝ):∑ i:Fin 26,(terms d b i).1*(terms d b i).2=0 := by
  simp [Fin.sum_univ_succ,terms] <;> ring

theorem F_terms (d b t:ℝ):
    F d b t=∑ i:Fin 26,(terms d b i).1*Real.exp (-(terms d b i).2*t)/(1-Real.exp (-2*t))^2 := by
  unfold F X Y Z
  simp only [Fin.sum_univ_succ,terms,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.val_zero,Fin.val_succ,Fin.val_last,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
  -- expand each exponential exponent by addition
  simp_rw [show -(1/2+d)*t=-t/2+(-d*t) by ring,
    show -(5/2-d)*t=-t/2+(-(2-d)*t) by ring,
    show -(3/2+d)*t=-t/2+(-t)+(-d*t) by ring,
    show -(7/2-d)*t=-t/2+(-t)+(-(2-d)*t) by ring,
    show -(2*d)*t=(-d*t)+(-d*t) by ring,
    show -(4-2*d)*t=(-(2-d)*t)+(-(2-d)*t) by ring,
    show -(b+1/2)*t=-b*t+(-t/2) by ring,
    show -(b+3/2)*t=-b*t+(-t/2)+(-t) by ring,
    show -(b+5/2)*t=-b*t+(-t/2)+(-t)+(-t) by ring,
    show -(1/2:ℝ)*t=-t/2 by ring,
    show -(3/2:ℝ)*t=-t/2+(-t) by ring,
    show -(5/2:ℝ)*t=-t/2+(-t)+(-t) by ring,
    show -(b+d)*t=-b*t+(-d*t) by ring,
    show -(b+2-d)*t=-b*t+(-(2-d)*t) by ring,
    show -(b+1+d)*t=-b*t+(-t)+(-d*t) by ring,
    show -(b+3-d)*t=-b*t+(-t)+(-(2-d)*t) by ring,
    show -(1+d)*t=-t+(-d*t) by ring,
    show -(3-d)*t=-t+(-(2-d)*t) by ring,

    Real.exp_add]
  -- Alternative use normalization via exp identities for repeated half steps.
  have E:Real.exp (-t/2)^2=Real.exp (-t):=by rw [pow_two,← Real.exp_add];congr 1;ring
  have E2:Real.exp (-(2:ℝ)*t)=Real.exp (-t)^2:=by rw [pow_two,← Real.exp_add];congr 1;ring
  have E3:Real.exp (-(3:ℝ)*t)=Real.exp (-t)^3:=by rw [← Real.exp_nat_mul];norm_num
  norm_num
  try rw [E2]
  try rw [E3]
  rw [← E]
  ring_nf
  have H2:Real.exp (-(t*2))=Real.exp (t*(-1/2))^4:=by
    rw [← Real.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  have H3:Real.exp (-(t*3))=Real.exp (t*(-1/2))^6:=by
    rw [← Real.exp_nat_mul]
    congr 1 <;> push_cast <;> ring
  rw [H2,H3]
  have HR:Real.exp (-(t*d))*Real.exp (-(t*2)+t*d)=Real.exp (t*(-1/2))^4:=by
    rw [← Real.exp_add,← H2]
    congr 1 <;> ring
  try ring
  first | linear_combination HR * (1-Real.exp (t*(-1/2))^4*2+Real.exp (t*(-1/2))^8)⁻¹ | linear_combination -HR * (1-Real.exp (t*(-1/2))^4*2+Real.exp (t*(-1/2))^8)⁻¹

#print axioms exponents_pos
#print axioms coefficients_cancel
#print axioms moments_cancel
#print axioms F_terms
end Hilbert18BarnesTerms
