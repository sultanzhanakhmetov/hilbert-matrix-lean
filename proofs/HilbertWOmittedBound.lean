import HilbertWFlat
import HilbertScaledCutoff
import HilbertSmoothNormBound
import HilbertWeightedCutoff
open Filter Set Finset
open scoped Topology ENNReal
namespace HilbertWOmittedBound
open HilbertWFlat HilbertScaledCutoff HilbertSmoothNormBound HilbertWeightedCutoff HilbertWeightConjugation GreenSmoothFunctional
set_option maxHeartbeats 1000000

noncomputable def Uomit (a ρ : ℝ) : ℝ→ℝ := omitted (Wspec a) ρ

theorem Uomit_smoothAt (a ρ u : ℝ) (ha : 0<a) (hu : u∈Icc (0:ℝ) 4) :
    ContDiffAt ℝ 3 (Uomit a ρ) u :=
  omitted_smoothAt (Wspec a) ρ u 3 (Wspec_smoothAt a ha 3 u hu)

theorem Uomit_rate (a : ℝ) (ha : 0<a) :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ u∈Icc (0:ℝ) 4,∀ j≤3,
      |iteratedDeriv j (Uomit a ρ) u|≤K*ρ^p := by
  obtain ⟨r,hr,hr1,H,Hz⟩ := Wspec_flat_near a ha
  exact omitted_rate (Wspec a) r hr H Hz (fun u hu => Wspec_smoothAt a ha 3 u hu)

theorem omitted_ops_rate (α a : ℝ) (hα : 1/2≤α) (ha : 0<a) :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),
    ‖smoothOp α hα (Uomit a ρ)‖≤K*ρ^p ∧
    ∀ b L : ℝ,∀ hL : 0≤L,
    ‖(1+P α b L hL)*smoothOp α hα (Uomit a ρ)*invW α b L hL‖≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := weighted_smooth_bound α hα
  obtain ⟨K,hK,HK⟩ := Uomit_rate a ha
  let K' := K*(1+M*(44*Real.sqrt FourierC3Bound.reciprocalSquareSum))
  have hs : 0≤Real.sqrt FourierC3Bound.reciprocalSquareSum := Real.sqrt_nonneg _
  have hKK : K≤K' := by
    dsimp [K']
    nlinarith [mul_nonneg (mul_nonneg hM.le (by norm_num : 0≤(44:ℝ))) hs]
  refine ⟨K',hK.trans_le hKK,?_⟩
  intro p
  filter_upwards [self_mem_nhdsWithin,HK p] with ρ hρ H
  have hpρ : 0<ρ := hρ
  let U := Uomit a ρ
  let B := K*ρ^p
  have hB : 0≤B := by dsimp [B]; positivity
  have HAt : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 3 U u :=
    fun u hu=>Uomit_smoothAt a ρ u ha hu
  have HOn : ContDiffOn ℝ 3 U (Icc 0 4) := fun u hu=>(HAt u hu).contDiffWithinAt
  have Hnorm : ‖smoothOp α hα U‖≤B := by
    apply smoothOp_norm_bound α hα U HOn B hB
    intro u hu
    simpa using H u hu 0 (by decide)
  have Hcoeff := coeff_norm_bound U HAt B hB H
  change ‖smoothOp α hα U‖≤K'*ρ^p ∧ _
  refine ⟨Hnorm.trans (mul_le_mul_of_nonneg_right hKK (by positivity)),?_⟩
  intro b L hL
  calc
    _ ≤ ‖smoothOp α hα U‖+M*(∑' n,|GreenSmoothFunctional.a U n| *((n:ℝ)+1)^2) := HM b L hL U HOn
    _ ≤ B+M*(44*B*Real.sqrt FourierC3Bound.reciprocalSquareSum) :=
      add_le_add Hnorm (mul_le_mul_of_nonneg_left Hcoeff hM.le)
    _ = K'*ρ^p := by dsimp [B,K']; ring

#print axioms Uomit_rate
#print axioms omitted_ops_rate
end HilbertWOmittedBound
