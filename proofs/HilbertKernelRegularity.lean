import HilbertWFourierSmooth
import HilbertRetainedTail
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertKernelRegularity
open HilbertWFourierSmooth HilbertRetainedTail HilbertFourierIBP HilbertWReal HilbertReflectedPole HilbertWFlat
set_option maxHeartbeats 1000000

theorem osc_even (a t : ℝ) (ha : 0<a) :
    oscFT (fun x:ℝ=>Wc a (x:ℂ)) (-t)=oscFT (fun x:ℝ=>Wc a (x:ℂ)) t := by
  unfold oscFT
  let f := fun x:ℝ=>Complex.exp (((x*t:ℝ):ℂ)*I)*Wc a (x:ℂ)
  have E : (fun x:ℝ=>Complex.exp (((x*(-t):ℝ):ℂ)*I)*Wc a (x:ℂ))=fun x=>f (-x) := by
    funext x
    dsimp [f]
    rw [Wc_even a x ha]
    congr 2
    push_cast
    ring
  rw [E]
  change (∫ x:ℝ,f (-x))=∫ x:ℝ,f x
  have HH : Continuous f := (by dsimp [f]; exact (by fun_prop : Continuous (fun x:ℝ=>Complex.exp (((x*t:ℝ):ℂ)*I))).mul (HilbertAmplitudeDerivatives.Wc_smooth a).continuous)
  have J := integral_map (by fun_prop : AEMeasurable (fun x:ℝ=>-x) volume) (HH.aestronglyMeasurable : AEStronglyMeasurable f (Measure.map (fun x:ℝ=>-x) volume))
  rw [Measure.map_neg_eq_self] at J
  exact J.symm

theorem kW_even (a t : ℝ) (ha : 0<a) : kW a (-t)=kW a t := by
  unfold kW
  rw [osc_even a t ha]

theorem kW_form (a : ℝ) : kW a = fun t:ℝ=>(2*Real.pi)⁻¹*(oscFT (fun x:ℝ=>Wc a (x:ℂ)) t).re := by
  funext t
  unfold kW
  rw [show 2*(Real.pi:ℂ)=((2*Real.pi:ℝ):ℂ) by push_cast;ring,Complex.div_ofReal_re,div_eq_inv_mul]

theorem kW_smooth (a : ℝ) (m : ℕ) : ContDiff ℝ m (kW a) := by
  rw [kW_form]
  exact contDiff_const.mul (Complex.reCLM.contDiff.comp (W_osc_smooth a m))

theorem kW_deriv_decay (a r : ℝ) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ t≥0,|iteratedDeriv m (kW a) t|≤C*Real.exp (-r*t) := by
  obtain ⟨C,hC,H⟩:=W_osc_deriv_decay a r hr hr' m
  refine ⟨(2*Real.pi)⁻¹*C,by positivity,?_⟩
  intro t ht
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
    _ ≤ (2*Real.pi)⁻¹*(C*Real.exp (-r*t)) := mul_le_mul_of_nonneg_left (H t ht) (by positivity)
    _ = _ := by ring

noncomputable def plus (a t : ℝ) := kW a t-C0 a*Real.exp (-t/2)
noncomputable def minus (a t : ℝ) := kW a t-C0 a*Real.exp (t/2)
noncomputable def kernel (a t : ℝ) := kW a t-C0 a*Real.exp (-|t|/2)

theorem plus_smooth (a : ℝ) (m : ℕ) : ContDiff ℝ m (plus a) := by
  unfold plus
  exact (kW_smooth a m).sub (contDiff_const.mul (Real.contDiff_exp.comp (by fun_prop)))

theorem minus_smooth (a : ℝ) (m : ℕ) : ContDiff ℝ m (minus a) := by
  unfold minus
  exact (kW_smooth a m).sub (contDiff_const.mul (Real.contDiff_exp.comp (by fun_prop)))

theorem kernel_plus (a t : ℝ) (ht : 0≤t) : kernel a t=plus a t := by simp [kernel,plus,abs_of_nonneg ht]
theorem kernel_minus (a t : ℝ) (ht : t≤0) : kernel a t=minus a t := by simp [kernel,minus,abs_of_nonpos ht]
theorem kernel_even (a t : ℝ) (ha : 0<a) : kernel a (-t)=kernel a t := by simp [kernel,kW_even a t ha]
theorem kernel_continuous (a : ℝ) : Continuous (kernel a) := by
  unfold kernel
  exact (kW_smooth a 0).continuous.sub (continuous_const.mul (by fun_prop))

theorem exp_linear_deriv (c : ℝ) (m : ℕ) : iteratedDeriv m (fun t:ℝ=>Real.exp (c*t))=
    fun t=>c^m*Real.exp (c*t) := by
  induction m with
  | zero=>simp
  | succ m ih =>
    rw [iteratedDeriv_succ,ih]
    funext t
    have H := ((Real.hasDerivAt_exp (c*t)).comp t ((hasDerivAt_id t).const_mul c)).const_mul (c^m)
    convert H.deriv using 1 <;> simp [pow_succ] <;> ring

theorem plus_deriv_decay (a r : ℝ) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ t≥0,|iteratedDeriv m (plus a) t|≤C*Real.exp (-r*t) := by
  obtain ⟨C,hC,H⟩:=kW_deriv_decay a r hr hr' m
  let D := C+|C0 a| *(1/2:ℝ)^m
  refine ⟨D,by dsimp [D];positivity,?_⟩
  intro t ht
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
      exact add_le_add (H t ht) (by rw [← mul_assoc];exact mul_le_mul_of_nonneg_left HE (by positivity))
    _ = _ := by dsimp [D];ring

#print axioms kW_even
#print axioms kW_deriv_decay
#print axioms kernel_continuous
#print axioms plus_deriv_decay
end HilbertKernelRegularity
