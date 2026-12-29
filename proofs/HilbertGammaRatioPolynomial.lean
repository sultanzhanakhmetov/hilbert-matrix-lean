import HilbertBetaMoments
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
open Filter Set Finset MeasureTheory Complex
open scoped Topology
namespace HilbertGammaRatioPolynomial
open HilbertPochhammer HilbertBetaMoments
set_option maxHeartbeats 1000000

theorem beta_norm_le_one (z : ℂ) (d : ℝ) (hz : 1≤z.re) (hd : 1≤d) :
    ‖betaIntegral z (d:ℂ)‖≤1 := by
  have HI := betaWeight_integrable z (d:ℂ) (by linarith) (by simp;linarith)
  rw [← betaWeight_integral]
  calc
    _ ≤ ∫ x in Ioo (0:ℝ) 1, ‖betaWeight z (d:ℂ) x‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x in Ioo (0:ℝ) 1,(1:ℝ) := by
      apply integral_mono_ae HI.norm (integrable_const _)
      filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
      unfold betaWeight
      rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hx.1,
        show 1-(x:ℂ)=((1-x:ℝ):ℂ) by push_cast;ring,
        norm_cpow_eq_rpow_re_of_pos (by linarith [hx.2] : 0<1-x)]
      have H1 : 0≤(z-1).re := by simp;linarith
      have H2 : 0≤((d:ℂ)-1).re := by simp;linarith
      have Hx := Real.rpow_le_one hx.1.le hx.2.le H1
      have Hy := Real.rpow_le_one (by linarith [hx.2] : 0≤1-x) (by linarith [hx.1] : 1-x≤1) H2
      exact (mul_le_mul Hx Hy (Real.rpow_nonneg (by linarith [hx.2] : 0≤1-x) _) (by norm_num)).trans_eq (by ring)
    _ = _ := by simp [Real.volume_Ioo]

theorem Gamma_ratio_beta_bound (z : ℂ) (d : ℝ) (hz : 1≤z.re) (hd : 1≤d) :
    ‖Gamma z/Gamma (z+(d:ℂ))‖≤1/Real.Gamma d := by
  have hdp : 0<d := by linarith
  have hG : 0<Real.Gamma d := Real.Gamma_pos_of_pos hdp
  have H := beta_norm_le_one z d hz hd
  rw [betaIntegral_eq_Gamma_mul_div _ _ (by linarith) (by simp;linarith),
    norm_div,norm_mul,Gamma_ofReal,norm_real,Real.norm_eq_abs,abs_of_pos hG] at H
  have E : ‖Gamma z/Gamma (z+(d:ℂ))‖*Real.Gamma d≤1 := by
    rw [norm_div]
    convert H using 1 <;> ring
  exact (le_div_iff₀ hG).2 E

theorem Gamma_real_lower (D : ℝ) (hD : 1≤D) :
    ∃ c>0,∀ d∈Icc (1:ℝ) D,c≤Real.Gamma d := by
  have Hc : ContinuousOn Real.Gamma (Icc 1 D) := by
    intro x hx
    exact (Real.differentiableAt_Gamma (fun n=>by intro H; linarith [hx.1,Nat.cast_nonneg (α:=ℝ) n])).continuousAt.continuousWithinAt
  obtain ⟨x,hx,Hx⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hD) Hc
  refine ⟨Real.Gamma x,Real.Gamma_pos_of_pos (by linarith [hx.1]),?_⟩
  exact Hx

theorem Gamma_ne_zero_im (z : ℂ) (hz : z.im≠0) : Gamma z≠0 := by
  apply Gamma_ne_zero
  intro n H
  apply hz
  rw [H]
  simp

theorem gamma_shift_im (z : ℂ) (hz : z.im≠0) (n : ℕ) :
    Gamma (z+n)=rising z n*Gamma z := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [Nat.cast_succ,← add_assoc,Gamma_add_one _ (by
      intro H
      apply hz
      have HH := congrArg Complex.im H
      simpa using HH),ih,rising_succ]
    ring

noncomputable def vertical (r t : ℝ) : ℂ := (r:ℂ)+(t:ℂ)*I
theorem vertical_im (r t : ℝ) : (vertical r t).im=t := by simp [vertical]
theorem vertical_re (r t : ℝ) : (vertical r t).re=r := by simp [vertical]

theorem vertical_norm_lower (r t : ℝ) (ht : 1≤|t|) (j : ℕ) : 1≤‖vertical r t+(j:ℂ)‖ := by
  have H := abs_im_le_norm (vertical r t+(j:ℂ))
  rw [add_im,natCast_im,add_zero,vertical_im] at H
  exact ht.trans H

theorem rising_norm_lower (r t : ℝ) (ht : 1≤|t|) (n : ℕ) : 1≤‖rising (vertical r t) n‖ := by
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ,norm_mul]
    exact (by norm_num : (1:ℝ)≤1*1).trans (mul_le_mul ih (vertical_norm_lower r t ht n) (by norm_num) (norm_nonneg _))

theorem rising_norm_upper (R r t : ℝ) (hr : |r|≤R) (n : ℕ) :
    ‖rising (vertical r t) n‖≤(R+(n:ℝ)+|t|)^n := by
  have hR := (abs_nonneg r).trans hr
  induction n with
  | zero => simp [rising]
  | succ n ih =>
    rw [rising_succ,norm_mul]
    have h1 : ‖vertical r t+(n:ℂ)‖≤R+(n:ℝ)+|t| := by
      unfold vertical
      calc
        _ ≤ ‖(r:ℂ)+(t:ℂ)*I‖+‖(n:ℂ)‖ := norm_add_le _ _
        _ ≤ ‖(r:ℂ)‖+‖(t:ℂ)*I‖+‖(n:ℂ)‖ := add_le_add_right (norm_add_le _ _) _
        _ = |r|+|t|+(n:ℝ) := by simp [norm_mul,norm_real,Real.norm_eq_abs]
        _ ≤ _ := by linarith
    have HH : (R+(n:ℝ)+|t|)^n≤(R+(n+1:ℕ)+|t|)^n := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith
    rw [pow_succ]
    exact mul_le_mul (ih.trans HH) (h1.trans (by push_cast;linarith)) (norm_nonneg _) (by positivity)

/-- Polynomial bound on Gamma ratios in any bounded real strip, away from the real axis.
The proof uses only the beta integral and finite Gamma shifts, not Stirling. -/
theorem gamma_ratio_polynomial (R : ℝ) (hR : 0≤R) :
    ∃ C>0,∃ n : ℕ,∀ r s t : ℝ, |r|≤R → |s|≤R → 1≤|t| →
      ‖Gamma (vertical r t)/Gamma (vertical s t)‖≤C*(1+|t|)^n := by
  obtain ⟨k,hk⟩ := exists_nat_ge (R+1)
  obtain ⟨m,hm⟩ := exists_nat_ge (2*R+1)
  let D := 2*R+(m:ℝ)
  have hD : 1≤D := by dsimp [D];linarith
  obtain ⟨c,hc,hcD⟩ := Gamma_real_lower D hD
  let N := k+m
  let C := (1/c)*(R+(N:ℝ)+1)^N
  refine ⟨C,by dsimp [C]; positivity,N,?_⟩
  intro r s t hr hs ht
  have hti : t≠0 := by intro H; rw [H,abs_zero] at ht; norm_num at ht
  let z := vertical r t+(k:ℂ)
  let δ := s-r+(m:ℝ)
  have hz : 1≤z.re := by simp [z,vertical_re];linarith [(abs_le.mp hr).1]
  have hδ : δ∈Icc (1:ℝ) D := by
    dsimp [δ,D]
    constructor <;> linarith [(abs_le.mp hr).1,(abs_le.mp hr).2,(abs_le.mp hs).1,(abs_le.mp hs).2]
  have Hδ : 0<Real.Gamma δ := Real.Gamma_pos_of_pos (by linarith [hδ.1])
  have Hbeta := Gamma_ratio_beta_bound z δ hz hδ.1
  have HE : z+(δ:ℂ)=vertical s t+(N:ℂ) := by dsimp [z,δ,N,vertical];push_cast;ring
  rw [HE] at Hbeta
  have hΓr := Gamma_ne_zero_im (vertical r t) (by simpa [vertical_im] using hti)
  have hΓs := Gamma_ne_zero_im (vertical s t) (by simpa [vertical_im] using hti)
  have hRr : rising (vertical r t) k≠0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt ((zero_lt_one).trans_le (rising_norm_lower r t ht k)))
  have hRs : rising (vertical s t) N≠0 := by
    exact norm_ne_zero_iff.mp (ne_of_gt ((zero_lt_one).trans_le (rising_norm_lower s t ht N)))
  have Hshift : Gamma (vertical r t)/Gamma (vertical s t)=
      (Gamma z/Gamma (vertical s t+(N:ℂ)))*
        (rising (vertical s t) N/rising (vertical r t) k) := by
    dsimp [z]
    rw [gamma_shift_im _ (by simpa [vertical_im] using hti) k,
        gamma_shift_im _ (by simpa [vertical_im] using hti) N]
    field_simp [hΓr,hΓs,hRr,hRs]
  have Hrp : ‖rising (vertical r t) k‖≥1 := rising_norm_lower r t ht k
  have Hsp := rising_norm_upper R s t hs N
  have Hfac : R+(N:ℝ)+|t|≤(R+(N:ℝ)+1)*(1+|t|) := by nlinarith [mul_nonneg (show 0≤R+(N:ℝ) by positivity) (abs_nonneg t)]
  rw [Hshift,norm_mul]
  calc
    _ ≤ (1/Real.Gamma δ)*((R+(N:ℝ)+|t|)^N) := by
      apply mul_le_mul Hbeta _ (by positivity) (by positivity)
      rw [norm_div]
      exact (div_le_self (norm_nonneg _) Hrp).trans Hsp
    _ ≤ (1/c)*((R+(N:ℝ)+1)*(1+|t|))^N := by
      apply mul_le_mul (one_div_le_one_div_of_le hc (hcD δ hδ)) (pow_le_pow_left₀ (by positivity) Hfac _) (by positivity) (by positivity)
    _ = C*(1+|t|)^N := by unfold C;rw [mul_pow];ring

#print axioms beta_norm_le_one
#print axioms Gamma_ratio_beta_bound
#print axioms gamma_shift_im
#print axioms gamma_ratio_polynomial
end HilbertGammaRatioPolynomial
