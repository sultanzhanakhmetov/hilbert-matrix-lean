import HilbertSolutionAsymptotic
import HilbertWaveSymmetry

open Filter Set
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace HilbertOscillatingWaves
open HilbertGrowingFrequency HilbertExactTransfer HilbertComplexSolution HilbertComplexError HilbertWaveFrequency HilbertSolutionAsymptotic HilbertWaveSymmetry HilbertTransferMatrix
set_option maxHeartbeats 1000000

/-- Actual centered tail solutions in the whole growing frequency window.
The connection to the specific orthogonal polynomial requires its Darboux asymptotic. -/
theorem growing_waves (σ : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ b : ℝ in atTop,
      (∀ a, |a|≤2*b^(1/8:ℝ) → ∀ m≤5,
        ‖iteratedDeriv m (error b σ) a‖≤C*(1+|a|)^5/b^2) ∧
      (∀ a, error b σ (-a)=conj (error b σ a)) ∧
      (∀ a, sol b σ 0 a=phase (Real.log b) a*((1/Real.sqrt b:ℝ):ℂ)*(1+error b σ a)) ∧
      (∀ a, |a|≤2*b^(1/8:ℝ) → a≠0 →
        Tendsto (fun k : ℕ => ((Real.sqrt (b+k):ℝ):ℂ)*sol b σ k a-phase (Real.log (b+k)) a) atTop (𝓝 0)) ∧
      (∀ (a : ℝ), |a|≤2*b^(1/8:ℝ) → ∀ k : ℕ,
        ((dplus σ (b+(k+1:ℕ)):ℝ):ℂ)*(sol b σ (k+1) a-sol b σ (k+2) a)+
        ((dminus σ (b+(k+1:ℕ)):ℝ):ℂ)*(sol b σ (k+1) a-sol b σ k a)=
        ((lam a:ℝ):ℂ)*sol b σ (k+1) a) := by
  obtain ⟨C,hC,H⟩ := growing_error_bound σ
  obtain ⟨C',hC',H'⟩ := growing_products σ
  refine ⟨12^5*C,by positivity,?_⟩
  filter_upwards [H,H',eventually_ge_atTop (max 2 (2*|σ|))] with b h h' hb
  have hb2 : 2≤b := (le_max_left _ _).trans hb
  have hb0 : 0<b := by linarith
  have hσ : |σ|≤b/2 := by linarith [(le_max_right (2:ℝ) (2*|σ|)).trans hb]
  refine ⟨?_,fun a => error_symmetry b σ a hb2,fun a => sol_start b σ a hb0,
    fun a ha hane => solution_asymptotic b σ a hb0 hane (h'.2.2.1 a ha),?_⟩
  · intro a ha m hm
    have Hpow : (12+|a|)^5≤12^5*(1+|a|)^5 := by
      calc
        _ ≤ (12*(1+|a|))^5 := pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg a]) 5
        _ = _ := by ring
    calc
      _ ≤ C*(12+|a|)^5/b^2 := h a ha m hm
      _ ≤ C*(12^5*(1+|a|)^5)/b^2 := by gcongr
      _ = _ := by ring
  · intro a ha k
    have h1 := h'.2.2.2 k a ha
    have h2 := h'.2.2.2 (k+1) a ha
    have hs : |σ|≤(b+(k+1:ℕ))/2 := by
      have H : (0:ℝ)≤(k+1:ℕ) := by positivity
      linarith
    have hx : 2≤b+(k+1:ℕ) := by linarith [Nat.cast_nonneg (α:=ℝ) (k+1)]
    exact real_state_recurrence b σ a k h1 h2 (dplus_pos σ _ hx hs).ne'

#print axioms growing_waves
end HilbertOscillatingWaves
