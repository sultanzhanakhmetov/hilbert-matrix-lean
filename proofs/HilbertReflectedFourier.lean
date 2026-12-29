import HilbertSubtractedStrip
import HilbertRationalFourier
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertReflectedFourier
open HilbertReflectedPole HilbertReflectedSubtract HilbertSubtractedStrip HilbertStripContour
set_option maxHeartbeats 1000000

noncomputable def osc (T x : ℝ) : ℂ := Complex.exp (((x*T:ℝ):ℂ)*I)

theorem osc_norm (T x : ℝ) : ‖osc T x‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem twist_real (a b T x : ℝ) :
    twist a b T (point x 0)=osc T x*subtracted a b (x:ℂ) := by
  unfold twist osc point
  simp only [Complex.ofReal_zero,zero_mul,add_zero,ofReal_mul]
  congr 2
  ring

theorem subtracted_integrable (a b T : ℝ) (hb : 0≤b) :
    Integrable (fun x:ℝ=>osc T x*subtracted a b (x:ℂ)) := by
  obtain ⟨C,hC,H⟩ := strip_bound a b hb
  apply Integrable.mono' (integrable_inv_one_add_sq.const_mul C)
  · apply Continuous.aestronglyMeasurable
    apply Continuous.mul (by unfold osc; fun_prop)
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (analytic_strip a b hb (x:ℂ) (by simp) (by norm_num)).continuousAt.comp
      (f:=fun x:ℝ=>(x:ℂ)) Complex.continuous_ofReal.continuousAt
  · filter_upwards with x
    rw [norm_mul,osc_norm,one_mul]
    simpa [div_eq_mul_inv] using H (x:ℂ) (by simp) (by norm_num)

theorem subtracted_fourier_bound (a b : ℝ) (hb : 0≤b) :
    ∃ C>0, ∀ T≥0, ‖∫ x:ℝ, osc T x*subtracted a b (x:ℂ)‖≤
      C*Real.exp (-(5/4)*T) := by
  obtain ⟨C,hC,H⟩ := strip_bound a b hb
  refine ⟨C*Real.pi,by positivity,?_⟩
  intro T hT
  simp_rw [← twist_real]
  rw [twist_shift a b T hb hT]
  have Hnorm (x:ℝ) : ‖twist a b T (point x (5/4))‖ ≤
    (C*Real.exp (-(5/4)*T))*(1+x^2)⁻¹ := by
    rw [twist_norm,at_im]
    have J := H (point x (5/4)) (by norm_num) (by simp)
    rw [at_re] at J
    convert mul_le_mul_of_nonneg_left J (Real.exp_pos (-T*(5/4))).le using 1 <;>
      rw [show -T*(5/4)=-(5/4)*T by ring] <;> ring
  calc
    _ ≤ ∫ x:ℝ,(C*Real.exp (-(5/4)*T))*(1+x^2)⁻¹ :=
      norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _) (ae_of_all _ Hnorm)
    _ = _ := by rw [integral_const_mul,integral_univ_inv_one_add_sq];ring

theorem rational_osc_integrable (T : ℝ) :
    Integrable (fun x : ℝ=>osc T x/((x:ℂ)^2+1)) := by
  apply Integrable.mono' integrable_inv_one_add_sq
  · apply Continuous.aestronglyMeasurable
    apply Continuous.div (by unfold osc;fun_prop) (by fun_prop)
    intro x h
    have H := congrArg Complex.re h
    norm_num [pow_two,Complex.mul_re] at H
    nlinarith
  · filter_upwards with x
    rw [norm_div,osc_norm]
    have E : (x:ℂ)^2+1=((x^2+1:ℝ):ℂ) := by push_cast;ring
    rw [E,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity),one_div]
    rw [add_comm]

theorem reflected_fourier_bound (a b : ℝ) (hb : 0≤b) :
    ∃ C>0,∀ T≥0, ‖∫ x:ℝ,osc T x*reflected a b (x:ℂ)‖ ≤ C*Real.exp (-T) := by
  obtain ⟨C,hC,H⟩ := subtracted_fourier_bound a b hb
  let R := residue a b*(2*I)
  refine ⟨C+‖R‖*Real.pi,by positivity,?_⟩
  intro T hT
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
  have HH := H T hT
  calc
    _ ≤ ‖∫ x:ℝ, osc T x*subtracted a b (x:ℂ)‖+‖R*((Real.pi*Real.exp (-T):ℝ):ℂ)‖ := norm_add_le _ _
    _ ≤ C*Real.exp (-(5/4)*T)+‖R‖*(Real.pi*Real.exp (-T)) := by
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact add_le_add_right HH _
    _ ≤ _ := by
      have E : Real.exp (-(5/4)*T)≤Real.exp (-T) := Real.exp_le_exp.mpr (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left E hC.le]

#print axioms subtracted_fourier_bound
#print axioms reflected_fourier_bound
end HilbertReflectedFourier
