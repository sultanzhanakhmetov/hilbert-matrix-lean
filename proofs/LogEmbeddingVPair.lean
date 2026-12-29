import LogEmbeddingFourierPair
import ReferenceSymbolSmooth

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace LogEmbeddingVPair
open ScalarFourierConvolution ScalarFourierPairing LogEmbeddingFourierPoly LogEmbeddingFourierPair LogEmbeddingHilbert
open LogEmbeddingFunctional ReferenceSymbolAnalytic ReferenceSymbolSmooth GreenSmoothSymbol FourierIdentity
set_option maxHeartbeats 1000000

noncomputable def convV (a : ℝ) (x : ℝ→ℝ) (t : ℝ) : ℝ := ∫ u : ℝ,HilbertStatement.v a u*x (t-u)

theorem convV_complex (a : ℝ) (x : ℝ→ℝ) :
    CF (convV a x)=convC (fun t => (HilbertStatement.v a t:ℂ)) (CF x) := by
  funext t
  exact (conv_complex (HilbertStatement.v a) x t).symm

theorem convV_integrable (a : ℝ) (x : ℝ→ℝ) (hx : Integrable x) : Integrable (convV a x) := by
  have H := convC_integrable (fun t => (HilbertStatement.v a t:ℂ)) (CF x)
    (Complex.ofRealCLM.integrable_comp (FourierPair.v_integrable a)) (Complex.ofRealCLM.integrable_comp hx)
  rw [← convV_complex] at H
  have H' := Complex.reCLM.integrable_comp H
  simpa [CF] using H'

theorem FTH_convV (a : ℝ) (ha : 0<a) (x : H) (hx : Integrable (x:ℝ→ℝ))
    (hconv : MemLp (convV a (⇑x)) 2 volume) (ω : ℝ) :
    FTH (hconv.toLp (convV a (⇑x))) ω=(f a ω:ℂ)*FTH x ω := by
  unfold FTH
  have HE : (fun t => ((hconv.toLp (convV a (⇑x))) t:ℂ))=ᵐ[volume] CF (convV a (⇑x)) := by
    filter_upwards [hconv.coeFn_toLp] with t ht
    simp [CF,ht]
  rw [FT_congr HE,convV_complex]
  have Hv : Integrable (fun t => (HilbertStatement.v a t:ℂ)) := Complex.ofRealCLM.integrable_comp (FourierPair.v_integrable a)
  have Hx : Integrable (CF (⇑x)) := Complex.ofRealCLM.integrable_comp hx
  rw [FT_conv _ _ Hv Hx,FT_v a ha]
  rfl

theorem slim_v_pair (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) (x y : H) (g : ℝ→ℝ)
    (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g) (hgc : Continuous g)
    (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g)
    (hconv : MemLp (convV a (⇑x)) 2 volume) :
    ⟪slim α hα (U a) x,y⟫_ℝ=⟪hconv.toLp (convV a (⇑x)),y⟫_ℝ := by
  have H1 := slim_pair α hα (U a) (U_smooth a ha) x y g hx hg hgc hFg hy
  have Hc : Integrable (⇑(hconv.toLp (convV a (⇑x)))) := (convV_integrable a _ hx).congr hconv.coeFn_toLp.symm
  have H2 := pairingH _ y g Hc hg hgc hFg hy
  simp_rw [FTH_convV a ha x hx hconv] at H2
  simp_rw [U_res a _ ha] at H1
  exact_mod_cast H1.trans H2.symm

#print axioms convV_integrable
#print axioms FTH_convV
#print axioms slim_v_pair
end LogEmbeddingVPair
