import Hilbert18UniformWave
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace Hilbert18UniformWaveAll
open Hilbert18UniformWave Hilbert18AmplitudeUniform HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave
open HilbertCriticalHalfWave HilbertCriticalLocalHalf HilbertWaveDensity HilbertWaveFrequency HilbertWaveLemma
set_option maxHeartbeats 1500000

theorem half_B_bound (A:ℝ) : ∃ C>0,∀ a∈Ioc 0 A,‖B (1/2) a‖≤C := by
  obtain ⟨M,HM⟩:=(isCompact_Icc : IsCompact (Icc (0:ℝ) A)).bddAbove_image Bh_cont.norm.continuousOn
  refine ⟨1+|M|,by positivity,?_⟩
  intro a ha
  rw [B_half_eq a ha.1]
  exact (HM (mem_image_of_mem _ (show a∈Icc (0:ℝ) A from ⟨ha.1.le,ha.2⟩))).trans (by linarith [le_abs_self M])

theorem positive_wave_error_half (A:ℝ) (hA:0<A) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,∀ a∈Ioc 0 A,
      |Real.sqrt (X (1/2) j)*DualHahnCore.q (1/2) (a^2) j-mainWave (1/2) a (Real.log (X (1/2) j))|≤C/(X (1/2) j)^2 := by
  obtain ⟨D,hD,HD⟩:=wave_lemma (1/2) (by norm_num)
  obtain ⟨M,hM,HM⟩:=half_B_bound A
  have HX:Tendsto (X (1/2)) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop ((1/2:ℝ)/2) tendsto_natCast_atTop_atTop
  have Hwin:∀ᶠ j:ℕ in atTop,A≤2*(X (1/2) j)^(1/8:ℝ) := by
    have H:=(tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp HX
    filter_upwards [H.eventually_ge_atTop A] with j hj
    change A≤(X (1/2) j)^(1/8:ℝ) at hj
    linarith
  let C:=1+2*M*D*(1+A)^5
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [HD,Hwin,HX.eventually_ge_atTop 1] with j Hj hw hX a ha
  let N:=X (1/2) j
  let L:=Real.log N
  have HE:=Hj.1 a (by rw [abs_of_pos ha.1];exact ha.2.trans hw) 0 (by norm_num)
  rw [iteratedDeriv_zero,abs_of_pos ha.1] at HE
  have HE':‖E (1/2) j a‖≤D*(1+A)^5/N^2:=HE.trans (by gcongr <;> linarith [ha.1,ha.2])
  rw [mainWave,if_neg ha.1.ne',scaled_real (1/2) a (by norm_num) j ha.1 (Hj.2.2 a ha.1 (ha.2.trans hw))]
  let Z:=2*B (1/2) a*phase L a
  change |(Z*(1+E (1/2) j a)).re-Z.re|≤_
  rw [mul_add,mul_one,Complex.add_re,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  have HZ:‖Z‖≤2*M:=by unfold Z;rw [norm_mul,norm_mul,phase_norm,mul_one];norm_num;exact HM a ha
  exact (mul_le_mul HZ HE' (norm_nonneg _) (by positivity)).trans (by
    dsimp [C]
    calc
      _ = (2*M*D*(1+A)^5)/N^2 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))

theorem mainWave_bound (α A:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ a∈Icc 0 A,∀ L≥0,|mainWave α a L|≤C*waveScale α a L := by
  rcases eq_or_lt_of_le hα with h|h
  · rw [← h]
    obtain ⟨M,hM,HM⟩:=half_B_bound A
    refine ⟨1+2*M+1/Real.sqrt Real.pi,by positivity,?_⟩
    intro a ha L hL
    by_cases hz:a=0
    · subst a
      simp [mainWave,waveScale,abs_of_nonneg (Real.sqrt_nonneg Real.pi)]
      linarith
    · have HB:=HM a ⟨lt_of_le_of_ne ha.1 (Ne.symm hz),ha.2⟩
      have J:|(2*B (1/2) a*phase L a).re|≤2*M:=(Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_mul,phase_norm,mul_one];norm_num;exact HB)
      simpa [mainWave,waveScale,hz] using J.trans (by linarith [show 0≤1/Real.sqrt Real.pi by positivity] : 2*M≤1+2*M+1/Real.sqrt Real.pi)
  · obtain ⟨M,hM,HM⟩:=uniform_real_wave_bound α A h
    let C:=1+M+|G α| *(1+|κ α|)
    refine ⟨C,by dsimp [C];positivity,?_⟩
    intro a ha L hL
    by_cases hz:a=0
    · subst a
      simp only [mainWave,waveScale,if_neg (ne_of_gt h),if_true,abs_mul]
      have Hκ:|L+κ α|≤(1+|κ α|)*(1+L):=(abs_add_le _ _).trans (by rw [abs_of_nonneg hL];nlinarith [mul_nonneg hL (abs_nonneg (κ α))])
      exact (mul_le_mul_of_nonneg_left Hκ (abs_nonneg _)).trans (by rw [← mul_assoc]; apply mul_le_mul_of_nonneg_right _ (by linarith); dsimp [C];linarith)
    · have ha0:0<a:=lt_of_le_of_ne ha.1 (Ne.symm hz)
      have H:=HM a ⟨ha0,ha.2⟩ L hL 0 le_rfl
      simp only [add_zero] at H
      simp only [mainWave,waveScale,if_neg hz,if_neg (ne_of_gt h)]
      rw [phase_eq]
      have HS:0≤1+min L (1/a):=by linarith [le_min hL (div_nonneg zero_le_one ha0.le)]
      exact H.trans (mul_le_mul_of_nonneg_right (by dsimp [C];nlinarith [show 0≤|G α| *(1+|κ α|) by positivity]) HS)

theorem wave_error_uniform (α A:ℝ) (hα:1/2≤α) (hA:0<A) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,∀ a∈Icc 0 A,
      |Real.sqrt (X α j)*DualHahnCore.q α (a^2) j-mainWave α a (Real.log (X α j))|≤C*waveScale α a (Real.log (X α j))/(X α j)^2 := by
  have HX:Tendsto (X α) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  rcases eq_or_lt_of_le hα with h|h
  · subst α
    obtain ⟨C,hC,HC⟩:=positive_wave_error_half A hA
    obtain ⟨D,hD,HD⟩:=half_wave_zero
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [HC,HD] with j Hj H0 a ha
    simp only [waveScale,if_true,mul_one]
    rcases eq_or_lt_of_le ha.1 with hz|hz
    · rw [← hz]
      simp only [mainWave,if_true,zero_pow (by norm_num:2≠0)]
      exact H0.trans (div_le_div_of_nonneg_right (show D≤C+D by linarith) (sq_nonneg _))
    · exact (Hj a ⟨hz,ha.2⟩).trans (div_le_div_of_nonneg_right (show C≤C+D by linarith) (sq_nonneg _))
  · obtain ⟨C,hC,HC⟩:=positive_wave_error_general α A h hA
    obtain ⟨D,hD,HD⟩:=general_wave_zero α h
    refine ⟨C+D,by positivity,?_⟩
    filter_upwards [HC,HD,HX.eventually_ge_atTop 1] with j Hj H0 hN a ha
    have hL:=Real.log_nonneg hN
    rcases eq_or_lt_of_le ha.1 with hz|hz
    · rw [← hz]
      simp only [mainWave,waveScale,if_true,if_neg (ne_of_gt h),zero_pow (by norm_num:2≠0)]
      exact H0.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) (sq_nonneg _))
    · have HS:0≤waveScale α a (Real.log (X α j)):=by simp only [waveScale,if_neg (ne_of_gt h),if_neg hz.ne'];linarith [le_min hL (div_nonneg zero_le_one hz.le)]
      exact (Hj a ⟨hz,ha.2⟩).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) HS) (sq_nonneg _))

#print axioms half_B_bound
#print axioms positive_wave_error_half
#print axioms mainWave_bound
#print axioms wave_error_uniform
end Hilbert18UniformWaveAll
