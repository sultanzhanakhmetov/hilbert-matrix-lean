import Hilbert18UniformOmitRate
import HilbertCriticalWFlat
import HilbertCriticalOmitted
import HilbertWeightedCutoff5
import HilbertSquareUnclipped
import HilbertScaledCutoff5
import HilbertOmittedTailOps
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformOmitted5
open HilbertWFlat HilbertScaledCutoff HilbertSmoothNormBound HilbertWeightedCutoff HilbertWeightConjugation GreenSmoothFunctional HilbertWOmittedBound HilbertWOmittedScale HilbertOmittedUnclipped HilbertOmittedTailOps HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertTailColumns HilbertRetainedTail HilbertWeightConjugation HilbertWeightedCutoff HilbertSmoothNormBound HilbertTailCompression HilbertCriticalWFlat
open HilbertUnclippedWeight HilbertSquareUnclipped HilbertScaledCutoff5 HilbertWeightedCutoff5 HilbertSmoothNormBound5
set_option maxHeartbeats 1500000
open Hilbert18UniformOmitRate Hilbert18NearJets
theorem Uomit_smoothAt5_uniform (A a ρ u : ℝ) (hA:0≤A) (ha:a∈Icc 0 A)  (hu : u∈Icc (0:ℝ) 4) :
    ContDiffAt ℝ 5 (Uomit a ρ) u :=
  omitted_smoothAt (Wspec a) ρ u 5 ((W_UB A hA).1 a ha u hu 5)


theorem Uomit_rate5_uniform (A:ℝ) (hA:0≤A) :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ a∈Icc (0:ℝ) A,∀ u∈Icc (0:ℝ) 4,∀ j≤5,
      |iteratedDeriv j (Uomit a ρ) u|≤K*ρ^p :=
  omitted_rate5_uniform A hA

theorem omitted_ops_rate5_uniform (A α : ℝ) (hA:0≤A) (hα : 1/2≤α)  :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ a∈Icc 0 A,
    ‖smoothOp α hα (Uomit a ρ)‖≤K*ρ^p ∧
    ∀ b L : ℝ,∀ hL : 0≤L,
    ‖(1+P α b L hL)^2*smoothOp α hα (Uomit a ρ)*(invW α b L hL)^2‖≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := weighted_smooth2_bound α hα
  obtain ⟨K,hK,HK⟩ := Uomit_rate5_uniform A hA
  let K' := K*(1+M*(7680*Real.sqrt FourierC3Bound.reciprocalSquareSum))
  have hs : 0≤Real.sqrt FourierC3Bound.reciprocalSquareSum := Real.sqrt_nonneg _
  have hKK : K≤K' := by
    dsimp [K']
    nlinarith [mul_nonneg (mul_nonneg hM.le (by norm_num : 0≤(7680:ℝ))) hs]
  refine ⟨K',hK.trans_le hKK,?_⟩
  intro p
  filter_upwards [self_mem_nhdsWithin,HK p] with ρ hρ H
  intro a ha
  have hpρ : 0<ρ := hρ
  let U := Uomit a ρ
  let B := K*ρ^p
  have hB : 0≤B := by dsimp [B]; positivity
  have HAt : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 5 U u :=
    fun u hu=>Uomit_smoothAt5_uniform A a ρ u hA ha hu
  have HOn : ContDiffOn ℝ 5 U (Icc 0 4) := fun u hu=>(HAt u hu).contDiffWithinAt
  have Hnorm : ‖smoothOp α hα U‖≤B := by
    apply smoothOp_norm_bound α hα U (HOn.of_le (by norm_num)) B hB
    intro u hu
    simpa using H a ha u hu 0 (by decide)
  have Hcoeff := coeff_norm_bound5 U HAt B hB (H a ha)
  change ‖smoothOp α hα U‖≤K'*ρ^p ∧ _
  refine ⟨Hnorm.trans (mul_le_mul_of_nonneg_right hKK (by positivity)),?_⟩
  intro b L hL
  calc
    _ ≤ ‖smoothOp α hα U‖+M*(∑' n,|GreenSmoothFunctional.a U n| *((n:ℝ)+1)^4) := HM b L hL U HOn
    _ ≤ B+M*(7680*B*Real.sqrt FourierC3Bound.reciprocalSquareSum) :=
      add_le_add Hnorm (mul_le_mul_of_nonneg_left Hcoeff hM.le)
    _ = K'*ρ^p := by dsimp [B,K']; ring


theorem omitted_ops_n_rate5_uniform (A α : ℝ) (hA:0≤A) (hα : 1/2≤α)  :
    ∃ K>0,∀ p : ℕ,∀ᶠ n : ℕ in atTop,∀ a∈Icc 0 A,
      ‖smoothOp α hα (Uomit a (ρ n))‖≤K*((n:ℝ)⁻¹)^p ∧
      ∀ b L : ℝ,∀ hL : 0≤L,
      ‖(1+P α b L hL)^2*smoothOp α hα (Uomit a (ρ n))*(invW α b L hL)^2‖≤K*((n:ℝ)⁻¹)^p := by
  obtain ⟨K,hK,H⟩ := omitted_ops_rate5_uniform A α hA hα
  refine ⟨K,hK,?_⟩
  intro p
  filter_upwards [ρ_tendsto.eventually (H (4*p)),eventually_gt_atTop (0:ℕ)] with n Hn hn a ha
  have Hb := mul_le_mul_of_nonneg_left (ρ_power n hn p) hK.le
  exact ⟨(Hn a ha).1.trans Hb,fun b L hL=>((Hn a ha).2 b L hL).trans Hb⟩


theorem omitted_unclipped5_uniform (Pmax α : ℝ) (hmax:0≤Pmax) (hα : 1/2≤α)  (p : ℕ) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,∀ a∈Icc 0 Pmax,∀ b:ℝ,
      let A := smoothOp α hα (Uomit a (ρ n))
      ∃ B:Seq→L[ℝ] Seq,
        ‖A‖≤K*((n:ℝ)⁻¹)^p ∧ ‖B‖≤K*((n:ℝ)⁻¹)^p ∧
        ∀ i j,B (lp.single 2 j 1) i=
          (fullWeight α b i/fullWeight α b j)^2*A (lp.single 2 j 1) i := by
  obtain ⟨K,hK,H⟩:=omitted_ops_n_rate5_uniform Pmax α hmax hα
  refine ⟨K,hK,?_⟩
  filter_upwards [H p] with n Hn a ha b
  let A := smoothOp α hα (Uomit a (ρ n))
  let C := K*((n:ℝ)⁻¹)^p
  have hC : 0≤C := by dsimp [C];positivity
  have HC (L:ℝ) (hL:1≤L) : ‖(truncWeight (fullWeight α b) (fullWeight_one α b) L hL)^2*A*
      (truncInverse (fullWeight α b) (fullWeight_one α b) L hL)^2‖≤C := by
    rw [trunc_eq α b L hL,truncInv_eq α b L hL]
    exact (Hn a ha).2 b (L-1) (by linarith)
  obtain ⟨B,hB,HB⟩:=square_unclipped_exists A (fullWeight α b) (fullWeight_one α b) C hC HC
  refine ⟨B,(Hn a ha).1,hB,?_⟩
  intro i j
  rw [HB,inverse_single,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [← inv_pow]
  ring




#print axioms Uomit_smoothAt5_uniform
#print axioms Uomit_rate5_uniform
#print axioms omitted_ops_rate5_uniform
#print axioms omitted_ops_n_rate5_uniform
#print axioms omitted_unclipped5_uniform
end Hilbert18UniformOmitted5
