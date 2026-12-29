import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Complex.Basic
open MeasureTheory Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertEvenExtension
set_option maxHeartbeats 1000000

theorem halfline_extension (f : ℝ→ℂ) (hf : Integrable f)
    (H : ∀ᵐ x:ℝ, f (-x)=conj (f x)) :
    (∫ x:ℝ,f x)=(∫ x in Ioi (0:ℝ), f x+conj (f x)) := by
  have Hneg : Integrable (fun x=>f (-x)) := by
    have HH := hf
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)] at HH
    exact HH.comp_measurable (by fun_prop)
  have Hconj : Integrable (fun x=>conj (f x)) := by
    apply Integrable.mono' hf.norm (continuous_conj.aestronglyMeasurable.comp_aemeasurable hf.aemeasurable)
    filter_upwards with x
    simp
  have HS := integral_add_compl (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ))) hf
  rw [compl_Ioi] at HS
  rw [integral_add hf.integrableOn Hconj.integrableOn]
  have E : (∫ x in Ioi (0:ℝ),conj (f x)) = ∫ x in Ioi (0:ℝ), f (-x) :=
    integral_congr_ae (ae_restrict_of_ae (H.mono fun x hx=>hx.symm))
  rw [E,integral_comp_neg_Ioi,neg_zero]
  exact HS.symm

#print axioms halfline_extension
end HilbertEvenExtension
