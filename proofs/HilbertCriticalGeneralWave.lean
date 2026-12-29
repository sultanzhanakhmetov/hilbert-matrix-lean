import HilbertCriticalCoalescence
import HilbertCriticalAmplitudeDerivative
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCriticalGeneralWave
open HilbertCriticalRegularAmplitude HilbertCriticalAmplitudeDerivative HilbertCriticalCoalescence HilbertWaveLemma HilbertWaveFrequency
set_option maxHeartbeats 1500000

noncomputable def κ (α:ℝ):ℝ :=4*Real.log 2-ψ (α-1/2)

theorem G_pos (α:ℝ) (hα:1/2<α):0<G α:=by
  unfold G
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by linarith)))

theorem general_wave_zero (α:ℝ) (hα:1/2<α) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,
      |Real.sqrt (X α j)*DualHahnCore.q α 0 j-G α*(Real.log (X α j)+κ α)|≤
        C*(1+Real.log (X α j))/(X α j)^2 := by
  obtain ⟨D,hD,HD⟩:=wave_lemma α hα.le
  have HX:Tendsto (X α) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  have hG:=G_pos α hα
  let C:=1+G α*(1+|κ α|)*D
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [HD,HilbertWaveLocalSmooth.error_smooth_index α,HX.eventually_ge_atTop 1] with j Hj Hsm hX
  let y:=X α j
  have hy:0<y:=by dsimp [y];linarith
  have Hsm0:DifferentiableAt ℝ (E α j) 0:=by
    exact (Hsm 0 (by change |(0:ℝ)|<3*y^(1/8:ℝ);simp;positivity)).differentiableAt (by norm_num)
  have Hwave : ∀ᶠ x:ℝ in 𝓝[>] (0:ℝ), (DualHahnCore.q α (x^2) j:ℂ)=
    ((1/Real.sqrt (X α j):ℝ):ℂ)*(principal α x j+conj (principal α x j)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<2*y^(1/8:ℝ) by positivity))] with x hx hw
    exact Hj.2.2 x hx hw.le
  have H:=zero_endpoint α hα j Hsm0 (Hj.2.1 0) Hwave
  rw [A_deriv_zero α hα] at H
  have H0:(E α j 0).im=0:=by have HH:=congrArg Complex.im (Hj.2.1 0);simp at HH;linarith
  have Hform : Real.sqrt y*DualHahnCore.q α 0 j=G α*(Real.log y+κ α)*(1+(E α j 0).re)+G α*(deriv (E α j) 0).im := by
    rw [H]
    simp only [κ,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,H0,zero_mul,mul_zero,sub_zero,add_zero,zero_add,mul_one]
    dsimp [y]
    ring
  have Hbound0:=Hj.1 0 (by simp;positivity) 0 (by norm_num)
  have Hbound1:=Hj.1 0 (by simp;positivity) 1 (by norm_num)
  simp only [iteratedDeriv_zero,iteratedDeriv_one,abs_zero,add_zero,one_pow,mul_one] at Hbound0 Hbound1
  have Hb0:= (Complex.abs_re_le_norm (E α j 0)).trans Hbound0
  have Hb1:= (Complex.abs_im_le_norm (deriv (E α j) 0)).trans Hbound1
  have hlog:0≤Real.log y:=Real.log_nonneg hX
  rw [Hform,show G α*(Real.log y+κ α)*(1+(E α j 0).re)+G α*(deriv (E α j) 0).im-G α*(Real.log y+κ α)=G α*(Real.log y+κ α)*(E α j 0).re+G α*(deriv (E α j) 0).im by ring]
  calc
    _ ≤ |G α*(Real.log y+κ α)*(E α j 0).re|+|G α*(deriv (E α j) 0).im|:=abs_add_le _ _
    _ ≤ G α*(Real.log y+|κ α|)*(D/y^2)+G α*(D/y^2):=by
      simp only [abs_mul,abs_of_pos hG]
      have Hκ:= (abs_add_le (Real.log y) (κ α)).trans_eq (by rw [abs_of_nonneg hlog])
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left Hκ hG.le) Hb0 (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left Hb1 hG.le)
    _ ≤ C*(1+Real.log y)/y^2:=by
      have Hc: G α*(Real.log y+|κ α|+1)*D≤C*(1+Real.log y):=by
        dsimp [C]
        nlinarith [mul_nonneg (show 0≤G α*|κ α| *D by positivity) hlog]
      calc
        _ = G α*(Real.log y+|κ α|+1)*D/y^2:=by ring
        _ ≤ _:=div_le_div_of_nonneg_right Hc (sq_nonneg _)

#print axioms G_pos
#print axioms general_wave_zero
end HilbertCriticalGeneralWave
