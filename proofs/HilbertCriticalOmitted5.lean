import HilbertCriticalWFlat
import HilbertCriticalOmitted
import HilbertWeightedCutoff5
import HilbertSquareUnclipped
import HilbertScaledCutoff5
import HilbertOmittedTailOps
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalOmitted5
open HilbertWFlat HilbertScaledCutoff HilbertSmoothNormBound HilbertWeightedCutoff HilbertWeightConjugation GreenSmoothFunctional HilbertWOmittedBound HilbertWOmittedScale HilbertOmittedUnclipped HilbertOmittedTailOps HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertTailColumns HilbertRetainedTail HilbertWeightConjugation HilbertWeightedCutoff HilbertSmoothNormBound HilbertTailCompression HilbertCriticalWFlat
open HilbertUnclippedWeight HilbertSquareUnclipped HilbertScaledCutoff5 HilbertWeightedCutoff5 HilbertSmoothNormBound5
set_option maxHeartbeats 1500000
theorem Uomit_smoothAt5_crit (ρ u : ℝ)  (hu : u∈Icc (0:ℝ) 4) :
    ContDiffAt ℝ 5 (Uomit 0 ρ) u :=
  omitted_smoothAt (Wspec 0) ρ u 5 (Wspec_smoothAt_crit 5 u hu)


theorem Uomit_rate5_crit  :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ u∈Icc (0:ℝ) 4,∀ j≤5,
      |iteratedDeriv j (Uomit 0 ρ) u|≤K*ρ^p := by
  obtain ⟨r,hr,hr1,H,Hz⟩ := Wspec_flat_near_crit
  exact omitted_rate5 (Wspec 0) r hr H Hz (fun u hu => Wspec_smoothAt_crit 5 u hu)


theorem omitted_ops_rate5_crit (α : ℝ) (hα : 1/2≤α)  :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),
    ‖smoothOp α hα (Uomit 0 ρ)‖≤K*ρ^p ∧
    ∀ b L : ℝ,∀ hL : 0≤L,
    ‖(1+P α b L hL)^2*smoothOp α hα (Uomit 0 ρ)*(invW α b L hL)^2‖≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := weighted_smooth2_bound α hα
  obtain ⟨K,hK,HK⟩ := Uomit_rate5_crit
  let K' := K*(1+M*(7680*Real.sqrt FourierC3Bound.reciprocalSquareSum))
  have hs : 0≤Real.sqrt FourierC3Bound.reciprocalSquareSum := Real.sqrt_nonneg _
  have hKK : K≤K' := by
    dsimp [K']
    nlinarith [mul_nonneg (mul_nonneg hM.le (by norm_num : 0≤(7680:ℝ))) hs]
  refine ⟨K',hK.trans_le hKK,?_⟩
  intro p
  filter_upwards [self_mem_nhdsWithin,HK p] with ρ hρ H
  have hpρ : 0<ρ := hρ
  let U := Uomit 0 ρ
  let B := K*ρ^p
  have hB : 0≤B := by dsimp [B]; positivity
  have HAt : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 5 U u :=
    fun u hu=>Uomit_smoothAt5_crit ρ u hu
  have HOn : ContDiffOn ℝ 5 U (Icc 0 4) := fun u hu=>(HAt u hu).contDiffWithinAt
  have Hnorm : ‖smoothOp α hα U‖≤B := by
    apply smoothOp_norm_bound α hα U (HOn.of_le (by norm_num)) B hB
    intro u hu
    simpa using H u hu 0 (by decide)
  have Hcoeff := coeff_norm_bound5 U HAt B hB H
  change ‖smoothOp α hα U‖≤K'*ρ^p ∧ _
  refine ⟨Hnorm.trans (mul_le_mul_of_nonneg_right hKK (by positivity)),?_⟩
  intro b L hL
  calc
    _ ≤ ‖smoothOp α hα U‖+M*(∑' n,|GreenSmoothFunctional.a U n| *((n:ℝ)+1)^4) := HM b L hL U HOn
    _ ≤ B+M*(7680*B*Real.sqrt FourierC3Bound.reciprocalSquareSum) :=
      add_le_add Hnorm (mul_le_mul_of_nonneg_left Hcoeff hM.le)
    _ = K'*ρ^p := by dsimp [B,K']; ring


theorem omitted_ops_n_rate5_crit (α : ℝ) (hα : 1/2≤α)  :
    ∃ K>0,∀ p : ℕ,∀ᶠ n : ℕ in atTop,
      ‖smoothOp α hα (Uomit 0 (ρ n))‖≤K*((n:ℝ)⁻¹)^p ∧
      ∀ b L : ℝ,∀ hL : 0≤L,
      ‖(1+P α b L hL)^2*smoothOp α hα (Uomit 0 (ρ n))*(invW α b L hL)^2‖≤K*((n:ℝ)⁻¹)^p := by
  obtain ⟨K,hK,H⟩ := omitted_ops_rate5_crit α hα
  refine ⟨K,hK,?_⟩
  intro p
  filter_upwards [ρ_tendsto.eventually (H (4*p)),eventually_gt_atTop (0:ℕ)] with n Hn hn
  have Hb := mul_le_mul_of_nonneg_left (ρ_power n hn p) hK.le
  exact ⟨Hn.1.trans Hb,fun b L hL=>(Hn.2 b L hL).trans Hb⟩


theorem omitted_unclipped5_crit (α : ℝ) (hα : 1/2≤α)  (p : ℕ) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,∀ b:ℝ,
      let A := smoothOp α hα (Uomit 0 (ρ n))
      ∃ B:Seq→L[ℝ] Seq,
        ‖A‖≤K*((n:ℝ)⁻¹)^p ∧ ‖B‖≤K*((n:ℝ)⁻¹)^p ∧
        ∀ i j,B (lp.single 2 j 1) i=
          (fullWeight α b i/fullWeight α b j)^2*A (lp.single 2 j 1) i := by
  obtain ⟨K,hK,H⟩:=omitted_ops_n_rate5_crit α hα
  refine ⟨K,hK,?_⟩
  filter_upwards [H p] with n Hn b
  let A := smoothOp α hα (Uomit 0 (ρ n))
  let C := K*((n:ℝ)⁻¹)^p
  have hC : 0≤C := by dsimp [C];positivity
  have HC (L:ℝ) (hL:1≤L) : ‖(truncWeight (fullWeight α b) (fullWeight_one α b) L hL)^2*A*
      (truncInverse (fullWeight α b) (fullWeight_one α b) L hL)^2‖≤C := by
    rw [trunc_eq α b L hL,truncInv_eq α b L hL]
    exact Hn.2 b (L-1) (by linarith)
  obtain ⟨B,hB,HB⟩:=square_unclipped_exists A (fullWeight α b) (fullWeight_one α b) C hC HC
  refine ⟨B,Hn.1,hB,?_⟩
  intro i j
  rw [HB,inverse_single,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  rw [← inv_pow]
  ring



#print axioms Uomit_smoothAt5_crit
#print axioms Uomit_rate5_crit
#print axioms omitted_ops_rate5_crit
#print axioms omitted_ops_n_rate5_crit
#print axioms omitted_unclipped5_crit
end HilbertCriticalOmitted5
