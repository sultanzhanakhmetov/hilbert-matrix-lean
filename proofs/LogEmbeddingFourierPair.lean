import ScalarFourierPairing
import LogEmbeddingFourierPoly

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace
namespace LogEmbeddingFourierPair
open ScalarFourierConvolution ScalarFourierPairing LogEmbeddingFourierPoly LogEmbeddingHilbert LogEmbeddingFunctional
open GreenSmoothFunctional GreenSmoothSymbol GreenChebyshev ChebyshevDifference
set_option maxHeartbeats 1000000

noncomputable def poly (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (N : ℕ) : H→L[ℝ] H :=
  (a0 U) • 1+∑ m∈Finset.range N, (a U m) • T (Xlim α ha) (m+1)

noncomputable def symPoly (U : ℝ→ℝ) (N : ℕ) (ω : ℝ) : ℝ :=
  a0 U+∑ m∈Finset.range N, a U m*T (res ω/2-1) (m+1)

theorem poly_strong (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (x : H) :
    Tendsto (fun N => poly α ha U N x) atTop (𝓝 (slim α ha U x)) := by
  have HT := (slim_sum α ha U hU).hasSum.tendsto_sum_nat
  have H' := tendsto_const_nhds (x:=((a0 U) • (1:H→L[ℝ] H))) |>.add HT
  exact (ContinuousLinearMap.apply ℝ H x).continuous.continuousAt.tendsto.comp H'

theorem Mult.finset_sum {κ : Type*} (s : Finset κ) (A : κ→H→L[ℝ] H) (φ : κ→ℝ→ℝ)
    (h : ∀ k∈s, Mult (A k) (φ k)) : Mult (∑ k∈s,A k) (∑ k∈s,φ k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ⟨?_,?_⟩
    · intro x hx
      rw [ContinuousLinearMap.zero_apply]
      exact (integrable_zero ℝ ℝ volume).congr (Lp.coeFn_zero ℝ 2 volume).symm
    · intro x hx ω
      unfold FTH FT twist
      rw [ContinuousLinearMap.zero_apply]
      have H0 := Lp.coeFn_zero ℝ 2 (volume:Measure ℝ)
      simp only [Pi.zero_apply,ofReal_zero,zero_mul]
      apply integral_eq_zero_of_ae
      filter_upwards [H0] with t ht
      rw [show (0:H) t=0 from ht]
      simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self _ _)).add (ih (fun k hk => h k (Finset.mem_insert_of_mem hk)))

theorem poly_mult (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (N : ℕ) :
    Mult (poly α ha U N) (symPoly U N) := by
  have H := (Mult.one.smul (a0 U)).add (Mult.finset_sum (Finset.range N)
    (fun m => a U m • T (Xlim α ha) (m+1)) (fun m => a U m • fun ω => T (res ω/2-1) (m+1))
    (fun m hm => (Tlim_mult α ha (m+1)).smul (a U m)))
  convert H using 1
  funext ω
  simp [symPoly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

theorem pairingH (x y : H) (g : ℝ→ℝ) (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g)
    (hgc : Continuous g) (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g) :
    (⟪x,y⟫_ℝ:ℂ)=∫ ξ, FTH x (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ := by
  rw [L2.inner_def]
  change _=∫ ξ, FT (CF (⇑x)) (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ
  rw [← fourier_pair _ _ hx hg hgc hFg]
  congr 1
  apply integral_congr_ae
  filter_upwards [hy] with t ht
  rw [ht]
  simp [mul_comm]

theorem symbol_bound (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (N : ℕ) (ω : ℝ) :
    |symPoly U N ω|≤|a0 U|+∑' m,|a U m| := by
  have H := coeff_summable _ (a_weighted U hU)
  unfold symPoly
  refine (abs_add_le _ _).trans (add_le_add_left ?_ _)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (fun m hm => ?_)).trans (H.sum_le_tsum _ (fun _ _ => abs_nonneg _))
  rw [abs_mul]
  apply mul_le_of_le_one_right (abs_nonneg _)
  apply ChebyshevScalar.T_bound
  have h := res_mem ω
  constructor <;> linarith [h.1,h.2]

theorem symbol_limit (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (ω : ℝ) :
    Tendsto (fun N => symPoly U N ω) atTop (𝓝 (U (res ω))) := by
  have H : Summable (fun m => a U m*T (res ω/2-1) (m+1)) := by
    apply Summable.of_norm_bounded (coeff_summable _ (a_weighted U hU))
    intro m
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_of_le_one_right (abs_nonneg _)
    apply ChebyshevScalar.T_bound
    have h := res_mem ω
    constructor <;> linarith [h.1,h.2]
  rw [U_expansion U hU _ (res_mem ω)]
  exact (tendsto_const_nhds (x:=a0 U)).add H.hasSum.tendsto_sum_nat

theorem slim_pair (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (x y : H) (g : ℝ→ℝ) (hx : Integrable (x:ℝ→ℝ)) (hg : Integrable g)
    (hgc : Continuous g) (hFg : Integrable (𝓕 (CF g))) (hy : ⇑y=ᵐ[volume]g) :
    (⟪slim α ha U x,y⟫_ℝ:ℂ)=
      ∫ ξ, (U (res (-2*Real.pi*ξ)):ℂ)*FTH x (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ := by
  let F := fun N ξ => (symPoly U N (-2*Real.pi*ξ):ℂ)*FTH x (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ
  let G := fun ξ => (U (res (-2*Real.pi*ξ)):ℂ)*FTH x (-2*Real.pi*ξ)*(𝓕 (CF g)) ξ
  have Hpair (N : ℕ) : (⟪poly α ha U N x,y⟫_ℝ:ℂ)=∫ ξ,F N ξ := by
    rw [pairingH _ _ _ ((poly_mult α ha U N).integrable_map x hx) hg hgc hFg hy]
    apply integral_congr_ae
    filter_upwards with ξ
    unfold F
    rw [(poly_mult α ha U N).ft x hx]
  have HT : Tendsto (fun N => (⟪poly α ha U N x,y⟫_ℝ:ℂ)) atTop (𝓝 (⟪slim α ha U x,y⟫_ℝ:ℂ)) := by
    have H' : Tendsto (fun N => ⟪poly α ha U N x,y⟫_ℝ) atTop (𝓝 ⟪slim α ha U x,y⟫_ℝ) :=
      (poly_strong α ha U hU x).inner tendsto_const_nhds
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp H'
  simp_rw [Hpair] at HT
  let C := (|a0 U|+∑' m,|a U m|)*(∫ t : ℝ,‖x t‖)
  have HxF : Continuous (FTH x) := by
    have HH := FourierC2Integrable.fourier_continuous (CF (⇑x)) (Complex.ofRealCLM.integrable_comp hx)
    have E : FTH x=fun ω => 𝓕 (CF (⇑x)) (ω/(2*Real.pi)) := by funext ω; exact FT_fourier _ _
    change Continuous (FTH x)
    rw [E]
    exact HH.comp (by fun_prop)
  have HM (N : ℕ) : AEStronglyMeasurable (F N) volume := by
    have Hr : Continuous (fun ω : ℝ => res ω/2-1) := by
      have Hc : Continuous res := by
        unfold res
        exact Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
      exact (Hc.div_const 2).sub continuous_const
    have HTc (m : ℕ) : Continuous (fun ω : ℝ => T (res ω/2-1) m) := by
      induction m using Nat.twoStepInduction with
      | zero => simpa [T] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
      | one => simpa [T] using Hr
      | more m ih₀ ih₁ =>
        simp only [T]
        exact ((continuous_const.mul Hr).mul ih₁).sub ih₀
    have Hs : Continuous (symPoly U N) := by
      unfold symPoly
      exact continuous_const.add (continuous_finset_sum _ (fun m hm => continuous_const.mul (HTc _)))
    unfold F
    exact (((Complex.continuous_ofReal.comp (Hs.comp (by fun_prop))).comp continuous_id).mul (HxF.comp (by fun_prop))).aestronglyMeasurable.mul hFg.aestronglyMeasurable
  have Hlim : ∀ᵐ ξ : ℝ ∂volume, Tendsto (fun N => F N ξ) atTop (𝓝 (G ξ)) := by
    filter_upwards with ξ
    exact ((Complex.continuous_ofReal.continuousAt.tendsto.comp (symbol_limit U hU (-2*Real.pi*ξ))).mul_const _).mul_const _
  have Hbound (N : ℕ) : ∀ᵐ ξ : ℝ ∂volume, ‖F N ξ‖≤C*‖(𝓕 (CF g)) ξ‖ := by
    filter_upwards with ξ
    unfold F C
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply mul_le_mul (symbol_bound U hU N _) _ (norm_nonneg _) (by positivity)
    unfold FTH
    rw [FT_fourier]
    simpa [CF] using FourierC2Integrable.fourier_norm_le (CF (⇑x)) ((-2*Real.pi*ξ)/(2*Real.pi))
  have HD := tendsto_integral_filter_of_dominated_convergence (l:=atTop) (F:=F) (f:=G)
    (fun ξ => C*‖(𝓕 (CF g)) ξ‖) (Eventually.of_forall HM) (Eventually.of_forall Hbound) (hFg.norm.const_mul C) Hlim
  exact tendsto_nhds_unique HT HD

#print axioms poly_mult
#print axioms pairingH
#print axioms slim_pair
end LogEmbeddingFourierPair
