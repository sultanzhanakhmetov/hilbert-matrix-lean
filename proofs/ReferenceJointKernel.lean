import ReferenceGFIdentity
import ReferenceTiltedFourier

open MeasureTheory Set Filter Complex
open scoped Topology
namespace ReferenceJointKernel
open ReferenceGenerating ReferenceTiltedFourier
set_option maxHeartbeats 1000000

theorem G_trig (x z : ℝ) :
    G x z=Real.cos (Real.arctan z)*Real.exp (2*x*Real.arctan z) := by
  rw [G,sub_eq_add_neg,Real.exp_add,Real.cos_arctan]
  rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by positivity : 0<1+z^2)]
  rw [Real.exp_neg,show (1/2:ℝ)*Real.log (1+z^2)=Real.log (1+z^2)*(1/2) by ring]
  ring

theorem arctan_small (z : ℝ) (hz : |z|<1) : |Real.arctan z|<Real.pi/4 := by
  have H := abs_lt.mp hz
  apply abs_lt.mpr
  constructor
  · have HH := Real.arctan_strictMono H.1
    rwa [Real.arctan_neg,Real.arctan_one] at HH
  · have HH := Real.arctan_strictMono H.2
    rwa [Real.arctan_one] at HH

theorem sin_arctan_mul_cos (z : ℝ) : Real.sin (Real.arctan z)=z*Real.cos (Real.arctan z) := by
  rw [Real.sin_arctan,Real.cos_arctan]
  ring

noncomputable def tilt (z u t : ℝ) : ℂ :=
  (((Real.arctan z+Real.arctan u)/Real.pi:ℝ):ℂ) + (((t/(2*Real.pi):ℝ)):ℂ)*I

theorem tilt_small (z u t : ℝ) (hz : |z|<1) (hu : |u|<1) :
    |(tilt z u t).re|<1/2 := by
  unfold tilt
  simp only [add_re,mul_re,ofReal_re,ofReal_im,I_re,I_im,mul_zero,zero_mul,sub_zero,add_zero]
  rw [abs_div,abs_of_pos Real.pi_pos,div_lt_iff₀ Real.pi_pos]
  exact (abs_add_le _ _).trans_lt (by linarith [arctan_small z hz,arctan_small u hu])

noncomputable def denom (z u t : ℝ) : ℂ :=
    (Real.cosh (t/2):ℂ)*(1-(z:ℂ)*(u:ℂ))-(Real.sinh (t/2):ℂ)*((z:ℂ)+(u:ℂ))*I

noncomputable def cosProd (z u : ℝ) := Real.cos (Real.arctan z)*Real.cos (Real.arctan u)

theorem cosProd_pos (z u : ℝ) : 0<cosProd z u :=
  mul_pos (Real.cos_arctan_pos _) (Real.cos_arctan_pos _)

theorem tilt_cos (z u t : ℝ) :
    cos ((Real.pi:ℂ)*tilt z u t)=(cosProd z u:ℂ)*denom z u t := by
  unfold tilt
  have E : (Real.pi:ℂ)*((((Real.arctan z+Real.arctan u)/Real.pi:ℝ):ℂ) +
      (((t/(2*Real.pi):ℝ)):ℂ)*I) =
      ((Real.arctan z+Real.arctan u:ℝ):ℂ)+((t/2:ℝ):ℂ)*I := by
    push_cast
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [E,Complex.cos_add_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
    ← Complex.ofReal_cosh,← Complex.ofReal_sinh,Real.cos_add,Real.sin_add,
    sin_arctan_mul_cos,sin_arctan_mul_cos]
  unfold cosProd denom
  push_cast
  ring

/-- The two-variable joint Fourier transform of the two generating
functions, evaluated in closed form. -/
theorem joint_kernel (z u t : ℝ) (hz : |z|<1) (hu : |u|<1) :
    (∫ x : ℝ, exp (((t*x:ℝ):ℂ)*I)*((G x z*G x u:ℝ):ℂ)/(Real.cosh (Real.pi*x):ℂ)) =
      (denom z u t)⁻¹ := by
  let a := tilt z u t
  have E (x : ℝ) : exp (((t*x:ℝ):ℂ)*I)*((G x z*G x u:ℝ):ℂ)/(Real.cosh (Real.pi*x):ℂ) =
      (cosProd z u:ℂ)*(exp (a*((2*Real.pi*x:ℝ):ℂ))/(Real.cosh (Real.pi*x):ℂ)) := by
    rw [G_trig,G_trig]
    unfold cosProd a tilt
    push_cast
    have EE : ((((Real.arctan z+Real.arctan u)/Real.pi:ℝ):ℂ) +
        (((t/(2*Real.pi):ℝ)):ℂ)*I)*((2*Real.pi*x:ℝ):ℂ)=
        ((2*x*Real.arctan z:ℝ):ℂ)+((2*x*Real.arctan u:ℝ):ℂ)+(((t*x:ℝ):ℂ)*I) := by
      push_cast
      field_simp [Real.pi_ne_zero]
      <;> ring
    push_cast at EE
    rw [EE,exp_add,exp_add]
    ring
  simp_rw [E,integral_const_mul]
  rw [tilted_sech a (tilt_small z u t hz hu),show a=tilt z u t by rfl,tilt_cos,mul_inv_rev]
  have HC : (cosProd z u:ℂ)≠0 := ofReal_ne_zero.mpr (cosProd_pos z u).ne'
  calc
    _ = ((cosProd z u:ℂ)*(cosProd z u:ℂ)⁻¹)*(denom z u t)⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ HC,one_mul]

#print axioms G_trig
#print axioms tilt_cos
#print axioms joint_kernel
end ReferenceJointKernel
