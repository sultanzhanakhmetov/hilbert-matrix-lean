import HilbertLeadingCutoffError
import HilbertCutErrorBound
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18UniformOmittedFourier
open HilbertFrequencyCutoff HilbertCutErrorBound HilbertLocalProduct HilbertPolyExpIntegrable HilbertFourierIBP
set_option maxHeartbeats 1000000

open HilbertLeadingCutoffError
theorem omitted_fourier_uniform (P:Set ℝ) (A : ℝ→ℝ→ℂ) (hA : ∀ a∈P, ContDiff ℝ 5 (A a)) (c D : ℝ) (hc : 0<c) (hD : 0≤D)
    (HA : ∀ a∈P,∀ x,∀ j≤5,‖iteratedDeriv j (A a) x‖≤D*Real.exp (-c*|x|)) (p : ℕ) :
    ∃ K>0,∀ a∈P,∀ n≥1,∀ T:ℝ,(1+|T|)^5*‖oscFT (fun y=>omitC n y*A a y) T‖≤K/(n:ℝ)^p := by
  obtain ⟨B,hB,HB⟩:=omittedC_bound
  let I := ∫ x:ℝ,major (5+8*p) c x
  have hI : 0≤I := integral_nonneg (fun x=>by unfold major;positivity)
  let K := 1+2048*B*D*I
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro a ha n hn T
  let f := fun y=>omitC n y*A a y
  have hs : ContDiff ℝ 5 f := (omitC_smooth n 5).mul (hA a ha)
  let L := 32*B*D/(n:ℝ)^p
  have H (j : ℕ) (hj : j≤5) := norm_integral_bound (iteratedDeriv j f) (5+8*p) c L hc
    (by dsimp [L];positivity) ((hs.continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable)
    (fun x=>omitted_jet B D c hB hD HB (A a) (hA a ha) (HA a ha) n p hn x j hj)
  have HH := oscFT_decay f 5 hs (fun j hj=>(H j hj).1) T
  have H0 := (H 0 (by norm_num)).2
  rw [iteratedDeriv_zero] at H0
  have H5 := (H 5 le_rfl).2
  refine HH.trans ?_
  calc
    _ ≤ (2:ℝ)^5*(L*I+L*I) := mul_le_mul_of_nonneg_left (add_le_add H0 H5) (by positivity)
    _ = 2048*B*D*I/(n:ℝ)^p := by dsimp [L];ring
    _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [K];linarith) (by positivity)


#print axioms omitted_fourier_uniform
end Hilbert18UniformOmittedFourier
