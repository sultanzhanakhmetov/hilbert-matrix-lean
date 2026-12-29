import HilbertRetainedEntryBound
import HilbertSmoothEntry
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRetainedOperatorEntry
open HilbertRetainedEntryBound HilbertSmoothEntry HilbertActualWaveError HilbertWaveEntryPointwise HilbertWFlat
  HilbertWOmittedBound HilbertWOmittedScale HilbertScaledCutoff HilbertFrequencyCutoff HilbertCutErrorBound
  HilbertReflectedPole HilbertWReal HilbertFourierIBP GreenSmoothFunctional GreenSmoothSymbol
set_option maxHeartbeats 1000000

noncomputable def Ukeep (a : ℝ) (n : ℕ) (u : ℝ) : ℝ := Wspec a u - Uomit a (ρ n) u

theorem Ukeep_smooth (a : ℝ) (n : ℕ) (ha : 0<a) :
    ContDiffOn ℝ 3 (Ukeep a n) (Icc 0 4) :=
  (Wspec_C3 a ha).sub (fun u hu=>(Uomit_smoothAt a (ρ n) u ha hu).contDiffWithinAt)

theorem Ukeep_res (a : ℝ) (n : ℕ) (x : ℝ) :
    Ukeep a n (res x) = keep n x*Wspec a (res x) := by
  unfold Ukeep Uomit omitted keep
  ring

theorem Ukeep_entry (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n j l : ℕ) :
    (∫ x in Ioi (0:ℝ),entryNorm a α n j l x)=
      ((Real.sqrt (X α j)*Real.sqrt (X α l)*smoothOp α hα (Ukeep a n) (lp.single 2 l 1) j:ℝ):ℂ) := by
  rw [smooth_entry α hα _ (Ukeep_smooth a n ha)]
  push_cast
  rw [← integral_complex_ofReal,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  unfold entryNorm keepC
  rw [Wc_real a x ha]
  dsimp only
  rw [Ukeep_res a n x]
  push_cast
  ring

theorem Ukeep_split_entry (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (n j l : ℕ) :
    smoothOp α hα (Wspec a) (lp.single 2 l 1) j =
    smoothOp α hα (Ukeep a n) (lp.single 2 l 1) j + smoothOp α hα (Uomit a (ρ n)) (lp.single 2 l 1) j := by
  rw [smooth_entry α hα _ (Wspec_C3 a ha),smooth_entry α hα _ (Ukeep_smooth a n ha),
    smooth_entry α hα _ (fun u hu=>(Uomit_smoothAt a (ρ n) u ha hu).contDiffWithinAt)]
  have H : (fun x:ℝ=>Wspec a (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x)=
    (fun x:ℝ=>Ukeep a n (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x+
      Uomit a (ρ n) (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x) := by
    funext x
    unfold Ukeep
    ring
  -- integrability of smooth spectral products via bounded symbol and spectral q-product
  have I (U : ℝ→ℝ) (hU : ContinuousOn U (Icc 0 4)) :
    IntegrableOn (fun x:ℝ=>U (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x) (Ioi 0) := by
    have J : Continuous (fun y=>U (InfiniteGreenSpectral.R y)) := hU.comp_continuous InfiniteGreenSpectral.R_continuous (fun y=>InfiniteGreenSpectral.R_bounds y)
    obtain ⟨B,HB⟩:=isCompact_Icc.exists_bound_of_continuousOn hU
    have JI : Integrable (fun y=>U (InfiniteGreenSpectral.R y)*DualHahnCore.q α y j*DualHahnCore.q α y l) (DualHahnOrthogonality.spectralY α) := by
      apply Integrable.mono' ((DualHahnOrthogonality.spectral_q_product_integrable α hα j l).norm.const_mul B)
        ((J.mul (DualHahnOrthogonality.q_continuous α j)).mul (DualHahnOrthogonality.q_continuous α l)).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      have HB' := HB _ (InfiniteGreenSpectral.R_bounds y)
      rw [Real.norm_eq_abs] at HB'
      calc
        _ ≤ B*|DualHahnCore.q α y j| *|DualHahnCore.q α y l| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HB' (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs];ring
    have Q := (DualHahnOrthogonality.spectral_integrable_iff α hα _ ((J.mul (DualHahnOrthogonality.q_continuous α j)).mul
        (DualHahnOrthogonality.q_continuous α l))).mp JI
    simpa [MassEvaluation.mu,InfiniteGreenSpectral.R,res,max_eq_left (sq_nonneg _),one_div] using Q
  rw [H,integral_add (I _ (Ukeep_smooth a n ha).continuousOn) (I _ (fun u hu=>(Uomit_smoothAt a (ρ n) u ha hu).continuousAt.continuousWithinAt))]

#print axioms Ukeep_entry
#print axioms Ukeep_split_entry
end HilbertRetainedOperatorEntry
