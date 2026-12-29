import HilbertFrequencyCutoff
import HilbertWaveErrorProduct
import HilbertFourierIBP
import HilbertPolyExpIntegrable
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertCutErrorBound
open HilbertFrequencyCutoff HilbertWaveErrorProduct HilbertLocalProduct HilbertPolyExpIntegrable HilbertFourierIBP
set_option maxHeartbeats 1000000

noncomputable def keepC (n : ℕ) (x : ℝ) : ℂ := (keep n x:ℂ)

theorem keepC_smooth (n m : ℕ) : ContDiff ℝ m (keepC n) :=
  Complex.ofRealCLM.contDiff.comp (keep_smooth n m)

theorem keepC_deriv (n j : ℕ) (x : ℝ) :
    iteratedDeriv j (keepC n) x= ((iteratedDeriv j (keep n) x:ℝ):ℂ) := by
  change iteratedDeriv j (Complex.ofRealCLM ∘ keep n) x=_
  rw [iteratedDeriv_eq_iteratedFDeriv,Complex.ofRealCLM.iteratedFDeriv_comp_left
    (keep_smooth n j).contDiffAt le_rfl]
  rfl

theorem keepC_bound :
    ∃ B>0,∀ n≥1,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (keepC n) x‖≤B*(1+|x|)^5 := by
  obtain ⟨B,hB,H⟩ := keep_deriv_bound 5
  refine ⟨B,hB,?_⟩
  intro n hn x j hj
  rw [keepC_deriv,Complex.norm_real]
  exact H n hn x j hj

noncomputable def cutError (n : ℕ) (f g A : ℝ→ℂ) (x : ℝ) : ℂ :=
  errs f g x*(keepC n x*A x)

theorem cutError_zero_local (n : ℕ) (hn : 1≤n) (f g A : ℝ→ℂ) (x : ℝ)
    (hx : 2*(n:ℝ)^(1/8:ℝ)< |x|) :
    cutError n f g A =ᶠ[𝓝 x] (fun _ : ℝ=>(0:ℂ)) := by
  have H : {t : ℝ | 2*(n:ℝ)^(1/8:ℝ) < |t|}∈𝓝 x :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds hx
  filter_upwards [H] with t ht
  have Ht : 2*(n:ℝ)^(1/8:ℝ)≤|t| := le_of_lt ht
  simp [cutError,keepC,keep_high n hn t Ht]

theorem cutError_smooth (n : ℕ) (hn : 1≤n) (f g A : ℝ→ℂ)
    (hA : ContDiff ℝ 5 A)
    (hf : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 f x)
    (hg : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 g x) :
    ContDiff ℝ 5 (cutError n f g A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : |x|≤2*(n:ℝ)^(1/8:ℝ)
  · exact (errs_smoothAt f g x (hf x hx) (hg x hx)).mul
      ((keepC_smooth n 5).contDiffAt.mul hA.contDiffAt)
  · exact (contDiffAt_const : ContDiffAt ℝ 5 (fun _ : ℝ=>(0:ℂ)) x).congr_of_eventuallyEq
      (cutError_zero_local n hn f g A x (lt_of_not_ge hx))

theorem cutError_jet (B : ℝ) (hB : 0<B)
    (HB : ∀ n≥1,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (keepC n) x‖≤B*(1+|x|)^5)
    (n : ℕ) (hn : 1≤n) (N C D c : ℝ) (hN : 1≤N) (hC : 0≤C) (hD : 0≤D)
    (f g A : ℝ→ℂ) (hA : ContDiff ℝ 5 A)
    (hf : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 f x)
    (hg : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 g x)
    (Hf : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→∀ j≤5,‖iteratedDeriv j f x‖≤C*(1+|x|)^5/N^2)
    (Hg : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→∀ j≤5,‖iteratedDeriv j g x‖≤C*(1+|x|)^5/N^2)
    (HA : ∀ x,∀ j≤5,‖iteratedDeriv j A x‖≤D*Real.exp (-c*|x|)) :
    ∀ x,∀ j≤5,‖iteratedDeriv j (cutError n f g A) x‖≤
      (1024*(2*C+32*C^2)*B*D/N^2)*major 15 c x := by
  intro x j hj
  by_cases hx : |x|≤2*(n:ℝ)^(1/8:ℝ)
  · have Hkeep (i : ℕ) (hi : i≤5) :
      ‖iteratedDeriv i (fun x=>keepC n x*A x) x‖≤(32*B*D)*(1+|x|)^5*Real.exp (-c*|x|) := by
      have K := local_mul_deriv_bound (keepC n) A x i
        ((keepC_smooth n 5).contDiffAt.of_le (by exact_mod_cast hi))
        (hA.contDiffAt.of_le (by exact_mod_cast hi))
        (B*(1+|x|)^5) (D*Real.exp (-c*|x|))
        (by positivity) (by positivity) (fun k hk=>HB n hn x k (hk.trans hi)) (fun k hk=>HA x k (hk.trans hi))
      have H2 : (2:ℝ)^i≤32 := (pow_le_pow_right₀ (by norm_num) hi).trans_eq (by norm_num)
      exact K.trans ((mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right H2 (by positivity : 0≤B*(1+|x|)^5))
        (by positivity : 0≤D*Real.exp (-c*|x|))).trans_eq (by ring))
    have H := multiply_exp_jet (errs f g) (fun x=>keepC n x*A x) x (2*C+32*C^2) (32*B*D) c N
      10 5 j (by positivity) (by positivity) (by linarith) hj
      (errs_smoothAt f g x (hf x hx) (hg x hx)) ((keepC_smooth n 5).contDiffAt.mul hA.contDiffAt)
      (errs_deriv_bound f g x N C hN hC (hf x hx) (hg x hx) (Hf x hx) (Hg x hx)) Hkeep
    exact H.trans_eq (by unfold major;ring)
  · rw [(cutError_zero_local n hn f g A x (lt_of_not_ge hx)).iteratedDeriv_eq j]
    have Hz (k:ℕ) : iteratedDeriv k (fun _ : ℝ=>(0:ℂ))=fun _=>0 := by
      induction k with
      | zero=>rfl
      | succ k ih=>rw [iteratedDeriv_succ,ih,deriv_const']
    rw [Hz,norm_zero]
    unfold major
    positivity

theorem cutError_fourier (B : ℝ) (hB : 0<B)
    (HB : ∀ n≥1,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (keepC n) x‖≤B*(1+|x|)^5)
    (n : ℕ) (hn : 1≤n) (N C D c : ℝ) (hN : 1≤N) (hC : 0≤C) (hD : 0≤D) (hc : 0<c)
    (f g A : ℝ→ℂ) (hA : ContDiff ℝ 5 A)
    (hf : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 f x)
    (hg : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 g x)
    (Hf : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→∀ j≤5,‖iteratedDeriv j f x‖≤C*(1+|x|)^5/N^2)
    (Hg : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→∀ j≤5,‖iteratedDeriv j g x‖≤C*(1+|x|)^5/N^2)
    (HA : ∀ x,∀ j≤5,‖iteratedDeriv j A x‖≤D*Real.exp (-c*|x|)) (T : ℝ) :
    (1+|T|)^5*‖oscFT (cutError n f g A) T‖≤
    (65536*(2*C+32*C^2)*B*D*(∫ x:ℝ,major 15 c x))/N^2 := by
  have hs := cutError_smooth n hn f g A hA hf hg
  let K := 1024*(2*C+32*C^2)*B*D/N^2
  have H (j : ℕ) (hj : j≤5) := norm_integral_bound (iteratedDeriv j (cutError n f g A)) 15 c K hc
    (by dsimp [K];positivity)
    ((hs.continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable)
    (fun x=>cutError_jet B hB HB n hn N C D c hN hC hD f g A hA hf hg Hf Hg HA x j hj)
  have HH := oscFT_decay (cutError n f g A) 5 hs (fun j hj=>(H j hj).1) T
  have H0 := (H 0 (by norm_num)).2
  rw [iteratedDeriv_zero] at H0
  have H5 := (H 5 le_rfl).2
  refine HH.trans ?_
  calc
    _ ≤ (2:ℝ)^5*(K*(∫ x:ℝ,major 15 c x)+K*(∫ x:ℝ,major 15 c x)) :=
      mul_le_mul_of_nonneg_left (add_le_add H0 H5) (by positivity)
    _ = _ := by dsimp [K];ring

#print axioms cutError_smooth
#print axioms cutError_jet
#print axioms cutError_fourier
end HilbertCutErrorBound
