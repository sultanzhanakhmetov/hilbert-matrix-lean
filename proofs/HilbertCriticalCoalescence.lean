import HilbertCriticalRegularAmplitude
import HilbertWaveEntryPointwise
import HilbertWaveLocalSmooth
import Mathlib.Analysis.Calculus.Deriv.Slope
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCriticalCoalescence
open HilbertCriticalRegularAmplitude HilbertWaveDensity HilbertWaveFrequency HilbertWaveLemma
set_option maxHeartbeats 1500000

noncomputable def P (α:ℝ) (j:ℕ) (x:ℝ) : ℂ := A α x*phase (Real.log (X α j)) x*(1+E α j x)

theorem scaled_wave_im (α:ℝ) (hα:1/2≤α) (j:ℕ) (x:ℝ) (hx:0<x)
    (H : (DualHahnCore.q α (x^2) j:ℂ)=
       ((1/Real.sqrt (X α j):ℝ):ℂ)*(principal α x j+conj (principal α x j))) :
    Real.sqrt (X α j)*DualHahnCore.q α (x^2) j=(P α j x).im/x := by
  have Hq:=HilbertWaveEntryPointwise.q_scaled α j x hα H
  have Hp:(P α j x)=((2*x:ℝ):ℂ)*I*(B α x*(phase (Real.log (X α j)) x*(1+E α j x))) := by
    unfold P
    rw [A_eq α x hx.ne'];ring
  have Hr:=congrArg Complex.re Hq
  rw [HilbertWaveEntryPointwise.E_false] at Hr
  rw [show HilbertActualWaveError.X α j=X α j from rfl] at Hr
  change Real.sqrt (X α j)*DualHahnCore.q α (x^2) j=_ at Hr
  rw [Hp,div_eq_mul_inv]
  simp only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,sub_zero,add_zero,zero_add,one_mul,mul_one,Complex.add_re,Complex.conj_re] at Hr ⊢
  rw [Hr]
  field_simp [hx.ne']
  <;> try ring <;> simp

theorem zero_endpoint (α:ℝ) (hα:1/2<α) (j:ℕ)
    (Hsm: DifferentiableAt ℝ (E α j) 0)
    (Hsym:E α j (-0)=conj (E α j 0))
    (Hwave:∀ᶠ x:ℝ in 𝓝[>] (0:ℝ), (DualHahnCore.q α (x^2) j:ℂ)=
       ((1/Real.sqrt (X α j):ℝ):ℂ)*(principal α x j+conj (principal α x j))) :
    Real.sqrt (X α j)*DualHahnCore.q α 0 j=
      ((deriv (A α) 0+(G α:ℂ)*((Real.log (X α j):ℝ):ℂ)*I)*(1+E α j 0)+(G α:ℂ)*deriv (E α j) 0).im := by
  have HA:HasDerivAt (A α) (deriv (A α) 0) 0 := (A_diff α hα 0).hasDerivAt
  have Hphase:=phase_hasDeriv (Real.log (X α j)) 0
  have Hder:= (HA.mul Hphase).mul (Hsm.hasDerivAt.const_add 1)
  have Hd : HasDerivAt (P α j)
      ((deriv (A α) 0+(G α:ℂ)*((Real.log (X α j):ℝ):ℂ)*I)*(1+E α j 0)+(G α:ℂ)*deriv (E α j) 0) 0 := by
    convert Hder using 1 <;> simp [P,A_zero,phase] <;> try ring <;> simp
  have HE0:(E α j 0).im=0 := by
    have H:=congrArg Complex.im Hsym
    simp at H
    linarith
  have P0:(P α j 0).im=0:=by simp [P,A_zero,phase,Complex.mul_im,HE0]
  have HdIm := Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 Hd
  have HL:=HdIm.tendsto_slope_zero_right
  have Ht : Tendsto (fun x:ℝ=>(P α j x).im/x) (𝓝[>] (0:ℝ)) (𝓝 (((deriv (A α) 0+(G α:ℂ)*((Real.log (X α j):ℝ):ℂ)*I)*(1+E α j 0)+(G α:ℂ)*deriv (E α j) 0).im)) := by
    simpa [P0,div_eq_inv_mul,smul_eq_mul] using HL
  have Hq : ContinuousAt (fun x:ℝ=>Real.sqrt (X α j)*DualHahnCore.q α (x^2) j) 0 :=
    continuousAt_const.mul ((DualHahnOrthogonality.q_continuous α j).continuousAt.comp (by fun_prop))
  have Hsame : (fun x:ℝ=>(P α j x).im/x)=ᶠ[𝓝[>] (0:ℝ)] (fun x=>Real.sqrt (X α j)*DualHahnCore.q α (x^2) j) := by
    filter_upwards [self_mem_nhdsWithin,Hwave] with x hx hw
    exact (scaled_wave_im α hα.le j x hx hw).symm
  have HEq := tendsto_nhds_unique ((Hq.tendsto.mono_left nhdsWithin_le_nhds)) (Ht.congr' Hsame)
  simpa using HEq

#print axioms scaled_wave_im
#print axioms zero_endpoint
end HilbertCriticalCoalescence
