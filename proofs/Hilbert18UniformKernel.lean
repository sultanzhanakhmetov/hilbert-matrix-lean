import Hilbert18ComplexJoint
import HilbertKernelRegularity
import HilbertAnalyticAmplitude
import HilbertStripContour
import HilbertPolyExpIntegrable
open Filter Set Complex MeasureTheory Metric
open scoped Topology
namespace Hilbert18UniformKernel
open HilbertAnalyticAmplitude HilbertReflectedPole HilbertStripContour HilbertPolyExpIntegrable
set_option maxHeartbeats 1000000

open Hilbert18ComplexJoint HilbertWContourMoments HilbertWFourierSmooth HilbertKernelRegularity HilbertRetainedTail HilbertWFlat HilbertFourierIBP
theorem moment_strip_norm_uniform (A r : ℝ) (hA:0≤A) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ a∈Icc 0 A,∀ z:ℂ, |z.im|≤r→‖moment a m z‖≤C*major m (Real.pi/2) z.re := by
  obtain ⟨C,hC,H⟩ := Wc_closed_strip_uniform A r hA hr hr'
  refine ⟨C,hC,?_⟩
  intro a ha z hz
  have Hnorm : ‖z‖≤1+|z.re| := by
    have E := norm_add_le (z.re:ℂ) ((z.im:ℂ)*I)
    rw [Complex.re_add_im, norm_mul, norm_I, mul_one, Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at E
    linarith
  unfold moment major
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) Hnorm m) (H a ha z hz) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem moment_fourier_decay_uniform (A r : ℝ) (hA:0≤A) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ a∈Icc 0 A,∀ T≥0,
      ‖∫ x:ℝ,Complex.exp (((x*T:ℝ):ℂ)*I)*(x:ℂ)^m*Wc a (x:ℂ)‖≤C*Real.exp (-r*T) := by
  obtain ⟨C,hC,H⟩ := moment_strip_norm_uniform A r hA hr hr' m
  let JI := ∫ x:ℝ,major m (Real.pi/2) x
  have hI : 0≤JI := integral_nonneg (fun x=>by unfold major;positivity)
  refine ⟨1+C*JI,by positivity,?_⟩
  intro a ha T hT
  have E : (∫ x:ℝ,Complex.exp (((x*T:ℝ):ℂ)*I)*(x:ℂ)^m*Wc a (x:ℂ)) =
    ∫ x:ℝ,wave a m T (point x 0) := by
    apply integral_congr_ae
    filter_upwards with x
    unfold wave moment point
    simp
    ring
  rw [E,moment_shift a r T hr hr' hT m]
  have E2 (x:ℝ) : ‖wave a m T (point x r)‖≤(C*Real.exp (-r*T))*major m (Real.pi/2) x := by
    unfold wave
    rw [norm_mul,Complex.norm_exp]
    have E : (I*(T:ℂ)*point x r).re= -T*r := by simp [Complex.mul_re,Complex.mul_im]
    rw [E]
    have J := H a ha (point x r) (by simpa [abs_of_pos hr])
    rw [at_re] at J
    exact (mul_le_mul_of_nonneg_left J (Real.exp_pos _).le).trans_eq (by rw [show -T*r= -r*T by ring];ring)
  calc
    _ ≤ (∫ x:ℝ,(C*Real.exp (-r*T))*major m (Real.pi/2) x) :=
      norm_integral_le_of_norm_le ((major_integrable m (Real.pi/2) (by positivity)).const_mul _) (ae_of_all _ E2)
    _ = C*JI*Real.exp (-r*T) := by rw [integral_const_mul]; dsimp [JI];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

theorem kW_deriv_decay_uniform (A r : ℝ) (hA:0≤A) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ a∈Icc 0 A,∀ t≥0,|iteratedDeriv m (kW a) t|≤C*Real.exp (-r*t) := by
  obtain ⟨C,hC,H⟩:=moment_fourier_decay_uniform A r hA hr hr' m
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  intro a ha t ht
  rw [kW_form]
  have HS := W_osc_smooth a m
  have HE : iteratedDeriv m (fun t:ℝ=>(oscFT (fun x:ℝ=>Wc a (x:ℂ)) t).re) t=
    (iteratedDeriv m (oscFT (fun x:ℝ=>Wc a (x:ℂ))) t).re := by
    change iteratedDeriv m (Complex.reCLM ∘ oscFT (fun x:ℝ=>Wc a (x:ℂ))) t=_
    rw [iteratedDeriv_eq_iteratedFDeriv,Complex.reCLM.iteratedFDeriv_comp_left HS.contDiffAt le_rfl]
    rfl
  have HH : ContDiffAt ℝ m (fun t:ℝ=>(oscFT (fun x:ℝ=>Wc a (x:ℂ)) t).re) t := (Complex.reCLM.contDiff.comp HS).contDiffAt
  rw [iteratedDeriv_const_mul HH,HE,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (2*Real.pi)⁻¹*‖iteratedDeriv m (oscFT (fun x:ℝ=>Wc a (x:ℂ))) t‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ (2*Real.pi)⁻¹*(C*Real.exp (-r*t)) := mul_le_mul_of_nonneg_left (by rw [W_osc_deriv,norm_mul,norm_pow,norm_I,one_pow,one_mul];exact H a ha t ht) (by positivity)
    _ = _ := by ring

theorem plus_deriv_decay_uniform (A r : ℝ) (hA:0≤A) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ a∈Icc 0 A,∀ t≥0,|iteratedDeriv m (plus a) t|≤C*Real.exp (-r*t) := by
  obtain ⟨C,hC,H⟩:=kW_deriv_decay_uniform A r hA hr hr' m
  let D := C+|C0 A| *(1/2:ℝ)^m
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro a ha t ht
  have HC:|C0 a|≤|C0 A|:=by unfold C0;rw [abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)];linarith [pow_le_pow_left₀ ha.1 ha.2 2]
  unfold plus
  change |iteratedDeriv m (kW a-(fun t=>C0 a*Real.exp (-t/2))) t|≤_
  have HA : ContDiffAt ℝ m (fun t:ℝ=>C0 a*Real.exp (-t/2)) t := (contDiff_const.mul (Real.contDiff_exp.comp (by fun_prop))).contDiffAt
  rw [iteratedDeriv_sub (kW_smooth a m).contDiffAt HA]
  have E : (fun t:ℝ=>Real.exp (-t/2))=fun t=>Real.exp (-(1/2:ℝ)*t) := by funext t;congr 1;ring
  rw [show (fun t:ℝ=>C0 a*Real.exp (-t/2)) = (fun t=>C0 a*Real.exp (-(1/2:ℝ)*t)) from by funext x;congr 1;congr 1;ring]
  have HB : ContDiffAt ℝ m (fun t:ℝ=>Real.exp (-(1/2:ℝ)*t)) t := (Real.contDiff_exp.comp (by fun_prop)).contDiffAt
  rw [iteratedDeriv_const_mul HB,exp_linear_deriv]
  have HE : Real.exp (-(1/2:ℝ)*t)≤Real.exp (-r*t) := Real.exp_le_exp.mpr (by nlinarith)
  calc
    _ ≤ |iteratedDeriv m (kW a) t|+|C0 a*((-(1/2:ℝ))^m*Real.exp (-(1/2:ℝ)*t))| := abs_sub _ _
    _ ≤ C*Real.exp (-r*t)+|C0 a| *(1/2:ℝ)^m*Real.exp (-r*t) := by
      rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),abs_of_pos (Real.exp_pos _)]
      exact add_le_add (H a ha t ht) (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_left HE (by positivity))
    _ ≤ C*Real.exp (-r*t)+|C0 A| *(1/2:ℝ)^m*Real.exp (-r*t) := by gcongr
    _ = _ := by dsimp [D];ring


#print axioms moment_strip_norm_uniform
#print axioms moment_fourier_decay_uniform
#print axioms kW_deriv_decay_uniform
#print axioms plus_deriv_decay_uniform
end Hilbert18UniformKernel
