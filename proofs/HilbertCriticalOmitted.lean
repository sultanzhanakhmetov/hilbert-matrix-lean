import HilbertCriticalWFlat
import HilbertOmittedTailOps
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalOmitted
open HilbertWFlat HilbertScaledCutoff HilbertSmoothNormBound HilbertWeightedCutoff HilbertWeightConjugation GreenSmoothFunctional HilbertWOmittedBound HilbertWOmittedScale HilbertOmittedUnclipped HilbertOmittedTailOps HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertTailColumns HilbertRetainedTail HilbertWeightConjugation HilbertWeightedCutoff HilbertSmoothNormBound HilbertTailCompression HilbertCriticalWFlat
open HilbertUnclippedWeight
set_option maxHeartbeats 1500000
theorem Uomit_smoothAt_crit (ρ u : ℝ)  (hu : u∈Icc (0:ℝ) 4) :
    ContDiffAt ℝ 3 (Uomit 0 ρ) u :=
  omitted_smoothAt (Wspec 0) ρ u 3 (Wspec_smoothAt_crit 3 u hu)


theorem Uomit_rate_crit  :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ u∈Icc (0:ℝ) 4,∀ j≤3,
      |iteratedDeriv j (Uomit 0 ρ) u|≤K*ρ^p := by
  obtain ⟨r,hr,hr1,H,Hz⟩ := Wspec_flat_near_crit
  exact omitted_rate (Wspec 0) r hr H Hz (fun u hu => Wspec_smoothAt_crit 3 u hu)


theorem omitted_ops_rate_crit (α : ℝ) (hα : 1/2≤α)  :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),
    ‖smoothOp α hα (Uomit 0 ρ)‖≤K*ρ^p ∧
    ∀ b L : ℝ,∀ hL : 0≤L,
    ‖(1+P α b L hL)*smoothOp α hα (Uomit 0 ρ)*invW α b L hL‖≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := weighted_smooth_bound α hα
  obtain ⟨K,hK,HK⟩ := Uomit_rate_crit
  let K' := K*(1+M*(44*Real.sqrt FourierC3Bound.reciprocalSquareSum))
  have hs : 0≤Real.sqrt FourierC3Bound.reciprocalSquareSum := Real.sqrt_nonneg _
  have hKK : K≤K' := by
    dsimp [K']
    nlinarith [mul_nonneg (mul_nonneg hM.le (by norm_num : 0≤(44:ℝ))) hs]
  refine ⟨K',hK.trans_le hKK,?_⟩
  intro p
  filter_upwards [self_mem_nhdsWithin,HK p] with ρ hρ H
  have hpρ : 0<ρ := hρ
  let U := Uomit 0 ρ
  let B := K*ρ^p
  have hB : 0≤B := by dsimp [B]; positivity
  have HAt : ∀ u∈Icc (0:ℝ) 4, ContDiffAt ℝ 3 U u :=
    fun u hu=>Uomit_smoothAt_crit ρ u hu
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


theorem omitted_ops_n_rate_crit (α : ℝ) (hα : 1/2≤α)  :
    ∃ K>0,∀ p : ℕ,∀ᶠ n : ℕ in atTop,
      ‖smoothOp α hα (Uomit 0 (ρ n))‖≤K*((n:ℝ)⁻¹)^p ∧
      ∀ b L : ℝ,∀ hL : 0≤L,
      ‖(1+P α b L hL)*smoothOp α hα (Uomit 0 (ρ n))*invW α b L hL‖≤K*((n:ℝ)⁻¹)^p := by
  obtain ⟨K,hK,H⟩ := omitted_ops_rate_crit α hα
  refine ⟨K,hK,?_⟩
  intro p
  filter_upwards [ρ_tendsto.eventually (H (4*p)),eventually_gt_atTop (0:ℕ)] with n Hn hn
  have Hb := mul_le_mul_of_nonneg_left (ρ_power n hn p) hK.le
  exact ⟨Hn.1.trans Hb,fun b L hL=>(Hn.2 b L hL).trans Hb⟩


theorem omitted_unclipped_crit (α : ℝ) (hα : 1/2≤α)  (p : ℕ) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,∀ b:ℝ,
      let A := smoothOp α hα (Uomit 0 (ρ n))
      ∃ B:Seq→L[ℝ] Seq,
        ‖A‖≤K*((n:ℝ)⁻¹)^p ∧ ‖B‖≤K*((n:ℝ)⁻¹)^p ∧
        ∀ i j,B (lp.single 2 j 1) i=
          (fullWeight α b i/fullWeight α b j)*A (lp.single 2 j 1) i := by
  obtain ⟨K,hK,H⟩:=omitted_ops_n_rate_crit α hα
  refine ⟨K,hK,?_⟩
  filter_upwards [H p] with n Hn b
  let A := smoothOp α hα (Uomit 0 (ρ n))
  let C := K*((n:ℝ)⁻¹)^p
  have hC : 0≤C := by dsimp [C];positivity
  have HC (L:ℝ) (hL:1≤L) : ‖truncWeight (fullWeight α b) (fullWeight_one α b) L hL*A*
      truncInverse (fullWeight α b) (fullWeight_one α b) L hL‖≤C := by
    rw [trunc_eq α b L hL,truncInv_eq α b L hL]
    exact Hn.2 b (L-1) (by linarith)
  obtain ⟨B,hB,HB⟩:=unclipped_exists A (fullWeight α b) (fullWeight_one α b) C hC HC
  refine ⟨B,Hn.1,hB,?_⟩
  intro i j
  rw [HB,inverse_single,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  ring


theorem omitted_tail_ops_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      |A (lp.single 2 0 1) 0|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=smoothOp α hα (Uomit 0 (ρ n)) (lp.single 2 (n+j) 1) (n+i)) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)*A (lp.single 2 j 1) i) := by
  obtain ⟨K,hK,H⟩:=omitted_unclipped_crit α hα 3
  let C := K*(1+α/2)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn b hb hbN
  let A0 := smoothOp α hα (Uomit 0 (ρ n))
  obtain ⟨B0,hA0,hB0,HB0⟩:=Hn (Real.log b)
  let A := tail n A0
  let B := tail n B0
  have hA : ‖A‖≤K*((n:ℝ)⁻¹)^3 := (tail_norm n A0).trans hA0
  have hB : ‖B‖≤K*((n:ℝ)⁻¹)^3 := (tail_norm n B0).trans hB0
  have HA (i j : ℕ) : A (lp.single 2 j 1) i=A0 (lp.single 2 (n+j) 1) (n+i) := tail_entry n A0 i j
  have HB (i j : ℕ) : B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)*A (lp.single 2 j 1) i := by
    unfold B
    rw [tail_entry,HB0,full_tail_weight α b n i hb hbN,full_tail_weight α b n j hb hbN,HA]
  have Hc : K*((n:ℝ)⁻¹)^3≤C*omega (X α n) 0/(n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (n_inv_cubic α hα n hn) hK.le).trans_eq (by dsimp [C];ring)
  have hN : 1≤X α n := X_ge α hα n hn
  have Hom : omega (X α n) 0≤1 := by unfold omega;push_cast;simp;exact (inv_le_one₀ (by linarith : 0<X α n)).2 hN
  have Hnorm : C*omega (X α n) 0/(n:ℝ)^2≤C/(n:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using mul_le_mul_of_nonneg_left Hom hC.le
  have hsingle : ‖lp.single (E:=fun _ : ℕ=>ℝ) 2 0 (1:ℝ)‖=1 := by simp
  have Hdiag : |A (lp.single 2 0 1) 0|≤‖A‖ := by
    have H1 := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (A (lp.single 2 0 1)) 0
    rw [Real.norm_eq_abs] at H1
    exact H1.trans ((ContinuousLinearMap.le_opNorm A _).trans_eq (by rw [hsingle,mul_one]))
  have Hcol : ‖B (lp.single 2 0 1)‖≤‖B‖ := (ContinuousLinearMap.le_opNorm B _).trans_eq (by rw [hsingle,mul_one])
  refine ⟨A,B,hA.trans (Hc.trans Hnorm),hB.trans (Hc.trans Hnorm),Hdiag.trans (hA.trans Hc),?_,HA,HB⟩
  exact Hcol.trans (hB.trans (Hc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (omega_le_sw _ hN) hC.le) (by positivity))))

#print axioms Uomit_smoothAt_crit
#print axioms Uomit_rate_crit
#print axioms omitted_ops_rate_crit
#print axioms omitted_ops_n_rate_crit
#print axioms omitted_unclipped_crit
#print axioms omitted_tail_ops_crit
end HilbertCriticalOmitted
