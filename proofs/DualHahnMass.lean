import DualHahnGamma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
Density normalization and a smaller analytic target for the three-Gamma
mass. The shifted masses needed in the paper can be derived by a scalar
recurrence from the unshifted masses; no general Wilson integral is needed.
-/
open MeasureTheory Finset Filter Set Complex
open scoped BigOperators Topology ComplexConjugate
namespace DualHahnMass
open DualHahnGamma

/-- Half-integral Gamma norm, directly from Euler reflection. -/
theorem gamma_half_norm_sq (x : ℝ) :
    ‖Gamma ((1/2:ℂ)+(x:ℂ)*I)‖^2 = Real.pi/Real.cosh (Real.pi*x) := by
  let z : ℂ := 1/2+(x:ℂ)*I
  have hc : 1-z = conj z := by
    apply Complex.ext <;> simp [z] <;> ring
  have hs : sin ((Real.pi:ℂ)*z) = (Real.cosh (Real.pi*x):ℂ) := by
    dsimp [z]
    rw [show (Real.pi:ℂ)*(1/2+(x:ℂ)*I) = ((Real.pi*x:ℝ):ℂ)*I+(Real.pi:ℂ)/2 by push_cast; ring,
      Complex.sin_add_pi_div_two, Complex.cos_mul_I, ← Complex.ofReal_cosh]
  have H := Gamma_mul_Gamma_one_sub z
  rw [hc,Gamma_conj,hs] at H
  have H' := congrArg norm H
  rw [norm_mul,norm_conj,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg Real.pi_pos.le,
    abs_of_pos (Real.cosh_pos _)] at H'
  simpa [z,pow_two] using H'

/-- Imaginary-axis Gamma norm, obtained from reflection and the recurrence. -/
theorem gamma_imag_norm_sq (x : ℝ) (hx : 0<x) :
    ‖Gamma ((x:ℂ)*I)‖^2 = Real.pi/(x*Real.sinh (Real.pi*x)) := by
  let z : ℂ := (x:ℂ)*I
  have hz : z ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr hx.ne') I_ne_zero
  have hcz : conj z ≠ 0 := by simpa using hz
  have hc : 1-z = conj z+1 := by dsimp [z]; simp [map_mul,conj_I]; ring
  have hs : sin ((Real.pi:ℂ)*z) = ((Real.sinh (Real.pi*x):ℝ):ℂ)*I := by
    dsimp [z]
    rw [show (Real.pi:ℂ)*((x:ℂ)*I) = ((Real.pi*x:ℝ):ℂ)*I by push_cast; ring,
      Complex.sin_mul_I, ← Complex.ofReal_sinh]
  have H := Gamma_mul_Gamma_one_sub z
  rw [hc,Gamma_add_one _ hcz,Gamma_conj,hs] at H
  have H' := congrArg norm H
  have hsp : 0 < Real.sinh (Real.pi*x) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  simp only [norm_mul,norm_div,norm_conj,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] at H'
  rw [abs_of_nonneg Real.pi_pos.le,abs_of_pos hsp] at H'
  have hzn : ‖z‖=x := by dsimp [z]; rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_of_pos hx]
  rw [hzn] at H'
  apply (eq_div_iff (mul_ne_zero hx.ne' hsp.ne')).mpr
  apply (eq_div_iff hsp.ne').mp at H'
  nlinarith [H']

/-- The weight in §2.1 really is the stated tanh/Gamma density on x>0. -/
theorem base_weight_rewrite (b x : ℝ) (hx : 0<x) :
    weight (1/2) b (1/2) x =
      4*Real.pi*x*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)) *
        ‖Gamma ((b:ℂ)+(x:ℂ)*I)‖^2 := by
  unfold weight
  push_cast
  have H := gamma_imag_norm_sq (2*x) (by positivity)
  push_cast at H
  rw [gamma_half_norm_sq x, H]
  rw [show Real.pi*(2*x)=2*(Real.pi*x) by ring, Real.sinh_two_mul]
  have hsp : 0<Real.sinh (Real.pi*x) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  have hcp : 0<Real.cosh (Real.pi*x) := Real.cosh_pos _
  field_simp [hx.ne',hsp.ne',hcp.ne',Real.pi_ne_zero]
  <;> ring

theorem density_rewrite (α x : ℝ) (hx : 0<x) :
    density α x =
      2*x*(Real.sinh (Real.pi*x)/Real.cosh (Real.pi*x)) *
        ‖Gamma (((α-1/2:ℝ):ℂ)+(x:ℂ)*I)‖^2/(Real.Gamma α)^2 := by
  unfold density
  rw [base_weight_rewrite _ x hx]
  by_cases hg : Real.Gamma α=0
  · simp [hg]
  · field_simp [hg,Real.pi_ne_zero,(Real.cosh_pos (Real.pi*x)).ne']
    <;> ring

/-- At the critical b=0 edge the density is exactly twice sech(πx). -/
theorem density_half (x : ℝ) (hx : 0<x) :
    density (1/2) x=2/Real.cosh (Real.pi*x) := by
  rw [density_rewrite _ x hx]
  norm_num
  rw [gamma_imag_norm_sq x hx]
  have hhalf : (Real.Gamma (1/2))^2 = Real.pi := by
    rw [Real.Gamma_one_half_eq,Real.sq_sqrt Real.pi_pos.le]
  rw [hhalf]
  have hsp : 0<Real.sinh (Real.pi*x) := Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos hx)
  field_simp [hx.ne',hsp.ne', (Real.cosh_pos (Real.pi*x)).ne',Real.pi_ne_zero]

/-- An elementary half-line sech integral, evaluated by its arctangent
antiderivative. -/
theorem halfline_sech :
    (∫ x in Ioi (0:ℝ), 1/Real.cosh (Real.pi*x)) = 1/2 := by
  let g : ℝ → ℝ := fun x => (2/Real.pi)*Real.arctan (Real.exp (Real.pi*x))
  have hg (x : ℝ) : HasDerivAt g (1/Real.cosh (Real.pi*x)) x := by
    have he : HasDerivAt (fun y : ℝ => Real.exp (Real.pi*y)) (Real.exp (Real.pi*x)*Real.pi) x :=
      by simpa using ((hasDerivAt_id x).const_mul Real.pi).exp
    have H := (he.arctan).const_mul (2/Real.pi)
    convert H using 1
    rw [Real.cosh_eq,Real.exp_neg]
    field_simp [Real.pi_ne_zero,(Real.exp_pos (Real.pi*x)).ne']
    <;> ring
  have hlim : Tendsto g atTop (𝓝 1) := by
    have hm : Tendsto (fun x : ℝ => Real.pi*x) atTop atTop :=
      (tendsto_id.const_mul_atTop Real.pi_pos)
    have he := Real.tendsto_exp_atTop.comp hm
    have ha := Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
    have H := (ha.comp he).const_mul (2/Real.pi)
    convert H using 1
    field_simp [Real.pi_ne_zero]
  have H := MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg'
    (a:=0) (fun x _ => hg x) (fun x hx => by positivity : ∀ x∈Ioi (0:ℝ), 0≤1/Real.cosh (Real.pi*x)) hlim
  have hzero : g 0=1/2 := by
    simp [g,Real.arctan_one]
    field_simp [Real.pi_ne_zero] <;> norm_num
  rw [hzero] at H
  linarith

/-- Unconditional normalization at α=1/2. -/
theorem density_half_mass :
    (∫ x in Ioi (0:ℝ), density (1/2) x) = 1 := by
  calc
    _ = ∫ x in Ioi (0:ℝ), 2/Real.cosh (Real.pi*x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact density_half x hx
    _ = 2*(∫ x in Ioi (0:ℝ), 1/Real.cosh (Real.pi*x)) := by
      simp_rw [div_eq_mul_inv,one_mul,integral_const_mul]
    _ = 1 := by rw [halfline_sech]; norm_num

#print axioms gamma_half_norm_sq
#print axioms gamma_imag_norm_sq
#print axioms base_weight_rewrite
#print axioms density_rewrite
#print axioms density_half
#print axioms halfline_sech
#print axioms density_half_mass


/-- Shift the second parameter by one, valid at the boundary b=0
because the spectral variable x is strictly positive. -/
theorem weight_shift_second (p b c x : ℝ) (hx : 0<x) :
    weight p (b+1) c x=(b^2+x^2)*weight p b c x := by
  let z : ℂ := (b:ℂ)+(x:ℂ)*I
  have hz : z≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [z] at hi
    linarith
  have hnorm : ‖z‖^2=b^2+x^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [z,pow_two]
  unfold weight
  rw [show (((b+1:ℝ):ℂ)+(x:ℂ)*I)=z+1 by dsimp [z]; push_cast; ring,
    Gamma_add_one _ hz,norm_mul,mul_pow,hnorm]
  dsimp [z]
  ring

/-- Exact recurrence for the family of shifted weights needed in the paper. -/
theorem shifted_weight_recurrence (b x : ℝ) (hx : 0<x) (k : ℕ) :
    weight (1/2+(k+1:ℕ)) b (1/2) x =
      weight (1/2+k) (b+1) (1/2) x +
      (((k:ℝ)+1/2)^2-b^2)*weight (1/2+k) b (1/2) x := by
  have h := weight_shift (1/2+(k:ℝ)) b (1/2) x (by positivity) 1
  norm_num at h
  rw [show (1/2+((k+1:ℕ):ℝ)) = 1/2+(k:ℝ)+1 by push_cast; ring,
    h,weight_shift_second _ _ _ _ hx]
  ring

/-- Integrability of all required shifted weights follows just from
integrability of the unshifted one-parameter family. -/
theorem shifted_weight_integrable (hbase : ∀ b : ℝ, 0≤b →
    IntegrableOn (weight (1/2) b (1/2)) (Ioi 0)) (k : ℕ) (b : ℝ) (hb : 0≤b) :
    IntegrableOn (weight (1/2+k) b (1/2)) (Ioi 0) := by
  induction k generalizing b with
  | zero => simpa using hbase b hb
  | succ k ih =>
    have H := (ih (b+1) (by linarith)).add
      ((ih b hb).const_mul (((k:ℝ)+1/2)^2-b^2))
    apply H.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact (shifted_weight_recurrence b x hx k).symm

/-- The shifted mass recurrence, given the unshifted integrability. -/
theorem shifted_mass_recurrence (hbase : ∀ b : ℝ, 0≤b →
    IntegrableOn (weight (1/2) b (1/2)) (Ioi 0)) (k : ℕ) (b : ℝ) (hb : 0≤b) :
    mass (1/2+(k+1:ℕ)) b (1/2) =
      mass (1/2+k) (b+1) (1/2) +
      (((k:ℝ)+1/2)^2-b^2)*mass (1/2+k) b (1/2) := by
  unfold mass
  have h1 := shifted_weight_integrable hbase k (b+1) (by linarith)
  have h2 := (shifted_weight_integrable hbase k b hb).const_mul (((k:ℝ)+1/2)^2-b^2)
  calc
    _ = ∫ x in Ioi (0:ℝ), weight (1/2+k) (b+1) (1/2) x+
      (((k:ℝ)+1/2)^2-b^2)*weight (1/2+k) b (1/2) x := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      exact shifted_weight_recurrence b x hx k
    _ = _ := by rw [integral_add h1 h2,integral_const_mul]

noncomputable def targetMass (k : ℕ) (b : ℝ) : ℝ :=
  2*Real.pi*Real.Gamma ((k:ℝ)+1)*Real.Gamma (b+1/2+(k:ℝ))*Real.Gamma (b+1/2)

theorem targetMass_step_k (k : ℕ) (b : ℝ) (hb : 0≤b) :
    targetMass (k+1) b = ((k:ℝ)+1)*(b+1/2+k)*targetMass k b := by
  unfold targetMass
  push_cast
  rw [show (k:ℝ)+1+1=((k:ℝ)+1)+1 by ring,
    show b+1/2+((k:ℝ)+1)=(b+1/2+k)+1 by ring,
    Real.Gamma_add_one (ne_of_gt (by positivity : 0<(k:ℝ)+1)),
    Real.Gamma_add_one (ne_of_gt (by positivity : 0<b+1/2+(k:ℝ)))]
  ring

theorem targetMass_step_b (k : ℕ) (b : ℝ) (hb : 0≤b) :
    targetMass k (b+1) = (b+1/2+k)*(b+1/2)*targetMass k b := by
  unfold targetMass
  rw [show b+1+1/2+(k:ℝ)=(b+1/2+k)+1 by ring, show b+1+1/2=(b+1/2)+1 by ring,
    Real.Gamma_add_one (ne_of_gt (by positivity : 0<b+1/2+(k:ℝ))),
    Real.Gamma_add_one (ne_of_gt (by positivity : 0<b+1/2))]
  ring

theorem targetMass_recurrence (k : ℕ) (b : ℝ) (hb : 0≤b) :
    targetMass (k+1) b = targetMass k (b+1)+(((k:ℝ)+1/2)^2-b^2)*targetMass k b := by
  rw [targetMass_step_k k b hb,targetMass_step_b k b hb]
  ring

/-- All the shifted three-Gamma mass evaluations needed for the manuscript
follow from the unshifted one-parameter evaluation with b≥0. This theorem
reduces the analytic obstacle to the base family and does not assume any
general Wilson integral. -/
theorem shifted_mass_of_base
    (hbase : ∀ b : ℝ, 0≤b →
      IntegrableOn (weight (1/2) b (1/2)) (Ioi 0) ∧
      mass (1/2) b (1/2)=2*Real.pi*(Real.Gamma (b+1/2))^2)
    (k : ℕ) (b : ℝ) (hb : 0≤b) :
    mass (1/2+k) b (1/2)=targetMass k b := by
  induction k generalizing b with
  | zero =>
    simpa [targetMass,Real.Gamma_one,pow_two,mul_assoc] using (hbase b hb).2
  | succ k ih =>
    rw [shifted_mass_recurrence (fun b hb => (hbase b hb).1) k b hb,
      ih (b+1) (by linarith),ih b hb, targetMass_recurrence k b hb]

/-- Consequently, all normalized basis moments of the paper follow from
the base family, with the product moments supplied by the separate
integrability reduction. -/
theorem all_basis_moments_of_base
    (hbase : ∀ b : ℝ, 0≤b → IntegrableOn (weight (1/2) b (1/2)) (Ioi 0) ∧
      mass (1/2) b (1/2)=2*Real.pi*(Real.Gamma (b+1/2))^2)
    (α : ℝ) (hα : 1/2≤α) (k : ℕ) :
    (∫ x in Ioi (0:ℝ), DualHahnCore.basis α (x^2) k*density α x)=1 := by
  apply basis_moment_of_mass α hα k
  have H := shifted_mass_of_base hbase k (α-1/2) (by linarith)
  rw [H]
  unfold targetMass
  rw [show α-1/2+1/2+(k:ℝ)=α+k by ring,show α-1/2+1/2=α by ring,add_comm (k:ℝ) 1]

#print axioms weight_shift_second
#print axioms shifted_weight_recurrence
#print axioms shifted_weight_integrable
#print axioms shifted_mass_recurrence
#print axioms targetMass_recurrence
#print axioms shifted_mass_of_base
#print axioms all_basis_moments_of_base

end DualHahnMass
