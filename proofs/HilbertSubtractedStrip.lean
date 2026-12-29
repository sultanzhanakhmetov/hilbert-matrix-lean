import HilbertSubtractedDecay
import HilbertStripContour
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertSubtractedStrip
open HilbertReflectedPole HilbertReflectedSubtract HilbertSubtractedDecay HilbertStripContour
set_option maxHeartbeats 1000000

theorem analytic_strip (a b : ℝ) (hb : 0≤b) (z : ℂ) (hz : 0≤z.im) (hz' : z.im≤5/4) :
    AnalyticAt ℂ (subtracted a b) z := by
  apply subtracted_analytic a b z hb (by linarith) (by linarith)
  rcases hb.eq_or_lt with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by linarith)

theorem strip_bound (a b : ℝ) (hb : 0≤b) :
    ∃ C>0,∀ z : ℂ, 0≤z.im → z.im≤5/4 →
      ‖subtracted a b z‖≤C/(1+z.re^2) := by
  obtain ⟨R,hR,H⟩ := subtracted_tail a b
  let S : Set ℂ := Icc (-R) R ×ℂ Icc 0 (5/4)
  have HS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have HC : ContinuousOn (subtracted a b) S := by
    intro z hz
    rw [show S=Icc (-R) R ×ℂ Icc 0 (5/4) by rfl,mem_reProdIm] at hz
    exact (analytic_strip a b hb z hz.2.1 hz.2.2).continuousAt.continuousWithinAt
  obtain ⟨K,HK⟩ := HS.exists_bound_of_continuousOn HC
  let C := 1+4*‖residue a b‖+(1+|K|)*(1+R^2)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro z hz hz'
  by_cases h : R≤|z.re|
  · exact (H z h (by rw [abs_of_nonneg hz];linarith)).trans
      (div_le_div_of_nonneg_right (by dsimp [C]; nlinarith [show 0≤(1+|K|)*(1+R^2) by positivity]) (by positivity))
  · have h' : |z.re|≤R := le_of_not_ge h
    have hzS : z∈S := by
      dsimp [S]
      exact mem_reProdIm.mpr ⟨abs_le.mp h',⟨hz,hz'⟩⟩
    have HK' := HK z hzS
    have Hsq : z.re^2≤R^2 := by
      have J := pow_le_pow_left₀ (abs_nonneg z.re) h' 2
      simpa [sq_abs] using J
    apply (le_div_iff₀ (by positivity : 0<1+z.re^2)).2
    calc
      _ ≤ (1+|K|)*(1+R^2) := mul_le_mul
        (HK'.trans ((le_abs_self _).trans (by linarith))) (by linarith) (by positivity) (by positivity)
      _ ≤ C := by dsimp [C]; linarith [norm_nonneg (residue a b)]

noncomputable def twist (a b T : ℝ) (z : ℂ) : ℂ := Complex.exp (I*(T:ℂ)*z)*subtracted a b z

theorem twist_norm (a b T : ℝ) (z : ℂ) :
    ‖twist a b T z‖=Real.exp (-T*z.im)*‖subtracted a b z‖ := by
  unfold twist
  rw [norm_mul,Complex.norm_exp]
  congr 2
  simp [Complex.mul_re,Complex.mul_im]

theorem twist_shift (a b T : ℝ) (hb : 0≤b) (hT : 0≤T) :
    (∫ x : ℝ,twist a b T (point x 0))=(∫ x : ℝ,twist a b T (point x (5/4))) := by
  obtain ⟨C,hC,H⟩ := strip_bound a b hb
  apply strip_shift _ _ C (by norm_num) hC.le
  · intro z hz hz'
    exact (by fun_prop : AnalyticAt ℂ (fun w:ℂ=>Complex.exp (I*(T:ℂ)*w)) z).mul
      (analytic_strip a b hb z hz hz')
  · intro z hz hz'
    rw [twist_norm]
    have Hexp : Real.exp (-T*z.im)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
    exact (mul_le_mul_of_nonneg_right Hexp (norm_nonneg _)).trans (by simpa using H z hz hz')

#print axioms analytic_strip
#print axioms strip_bound
#print axioms twist_norm
#print axioms twist_shift
end HilbertSubtractedStrip
