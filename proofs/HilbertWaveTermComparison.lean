import HilbertWaveEntryIntegral
import HilbertLeadingCutoffError
import HilbertReflectedTailPhase
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertWaveTermComparison
open HilbertWaveEntryIntegral HilbertWaveEntryPointwise HilbertActualWaveError HilbertWaveErrorProduct
  HilbertCutErrorBound HilbertFourierIBP HilbertLeadingCutoffError HilbertReflectedPole HilbertAmplitudeCommon
  HilbertAmplitudeDerivatives HilbertPolyExpIntegrable HilbertReflectedTailPhase
set_option maxHeartbeats 1000000

theorem osc_integrable (f : ℝ→ℂ) (hf : Integrable f) (T : ℝ) :
    Integrable (fun x=>Complex.exp (((x*T:ℝ):ℂ)*I)*f x) := by
  apply Integrable.mono' hf.norm
    ((by fun_prop : Continuous (fun x:ℝ=>Complex.exp (((x*T:ℝ):ℂ)*I))).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  filter_upwards with x
  rw [Pi.mul_apply,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul]

theorem term_eq (n : ℕ) (T : ℝ) (f g A : ℝ→ℂ) (x : ℝ) :
    generalTerm n T f g A x =
      Complex.exp (((x*T:ℝ):ℂ)*I)*A x+
      Complex.exp (((x*T:ℝ):ℂ)*I)*cutError n f g A x-
      Complex.exp (((x*T:ℝ):ℂ)*I)*(omitC n x*A x) := by
  unfold generalTerm HilbertWaveFrequency.phase cutError errs omitC
  push_cast
  ring

theorem term_integral (n : ℕ) (T : ℝ) (f g A : ℝ→ℂ)
    (hA : Integrable A) (hE : Integrable (cutError n f g A))
    (hO : Integrable (fun x=>omitC n x*A x)) :
    (∫ x:ℝ,generalTerm n T f g A x)=
      oscFT A T+oscFT (cutError n f g A) T-oscFT (fun x=>omitC n x*A x) T := by
  simp_rw [term_eq]
  unfold oscFT
  change (∫ x:ℝ, ((fun x=>Complex.exp (((x*T:ℝ):ℂ)*I)*A x)+(fun x=>Complex.exp (((x*T:ℝ):ℂ)*I)*cutError n f g A x)) x - Complex.exp (((x*T:ℝ):ℂ)*I)*(omitC n x*A x)) = _
  rw [integral_sub ((osc_integrable A hA T).add (osc_integrable _ hE T)) (osc_integrable _ hO T)]
  simp only [Pi.add_apply]
  rw [
    integral_add (osc_integrable A hA T) (osc_integrable _ hE T)]

theorem actual_term_integral (α a : ℝ) (hα : 1/2≤α) (ref : Bool) :
    ∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,∀ r s : Bool,∀ T:ℝ,
    let A : ℝ→ℂ := fun x=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ)
    (∫ x:ℝ,generalTerm n T (E α j r) (E α l s) A x)=
      oscFT A T+oscFT (cutError n (E α j r) (E α l s) A) T-
      oscFT (fun x=>omitC n x*A x) T := by
  obtain ⟨C,hC,H⟩:=local_bounds α hα
  obtain ⟨B,hB,HB⟩:=keepC_bound
  obtain ⟨B',hB',HB'⟩:=omittedC_bound
  let A : ℝ→ℂ := fun x=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ)
  have hA : ContDiff ℝ 5 A := by
    cases ref
    · exact (Wc_smooth a).of_le (by simp)
    · exact (reflected_smooth a (α-1/2) (by linarith)).of_le (by simp)
  have HAA : ∃ D>0,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j A x‖≤D*Real.exp (-(Real.pi/2)*|x|) := by
    cases ref
    · exact Wc_common a
    · exact reflected_common a (α-1/2) (by linarith)
  obtain ⟨D,hD,HA⟩:=HAA
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn j hj l hl r s T
  dsimp only
  change (∫ x:ℝ,generalTerm n T (E α j r) (E α l s) A x)=
      oscFT A T+oscFT (cutError n (E α j r) (E α l s) A) T-
      oscFT (fun x=>omitC n x*A x) T
  apply term_integral
  · exact (norm_integral_bound A 0 (Real.pi/2) D (by positivity) hD.le hA.continuous.aestronglyMeasurable
      (fun x=> by simpa [major] using HA x 0 (by norm_num))).1
  · have hs := cutError_smooth n hn (E α j r) (E α l s) A hA
      (fun x hx=>(Hn j hj r x hx).1) (fun x hx=>(Hn l hl s x hx).1)
    have J := norm_integral_bound (iteratedDeriv 0 (cutError n (E α j r) (E α l s) A))
      15 (Real.pi/2) (1024*(2*C+32*C^2)*B*D/(n:ℝ)^2) (by positivity) (by positivity)
      ((hs.continuous_iteratedDeriv 0 (by norm_num)).aestronglyMeasurable)
      (fun x=>cutError_jet B hB HB n hn (n:ℝ) C D (Real.pi/2) (by exact_mod_cast hn) hC.le hD.le
        (E α j r) (E α l s) A hA (fun x hx=>(Hn j hj r x hx).1) (fun x hx=>(Hn l hl s x hx).1)
        (fun x hx=>(Hn j hj r x hx).2) (fun x hx=>(Hn l hl s x hx).2) HA x 0 (by norm_num))
    simpa using J.1
  · have hs : ContDiff ℝ 5 (fun x=>omitC n x*A x) := (omitC_smooth n 5).mul hA
    have J := norm_integral_bound (iteratedDeriv 0 (fun x=>omitC n x*A x))
      (5+8*0) (Real.pi/2) (32*B'*D/(n:ℝ)^0) (by positivity) (by positivity)
      ((hs.continuous_iteratedDeriv 0 (by norm_num)).aestronglyMeasurable)
      (fun x=>omitted_jet B' D (Real.pi/2) hB' hD.le HB' A hA HA n 0 hn x 0 (by norm_num))
    simpa using J.1

#print axioms term_integral
#print axioms actual_term_integral
end HilbertWaveTermComparison
