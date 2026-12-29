import Hilbert18AmplitudeUniform
import HilbertCriticalGeneralWave
import HilbertCriticalLocalHalf
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace Hilbert18UniformWave
open Hilbert18AmplitudeUniform HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave
open HilbertCriticalHalfWave HilbertCriticalLocalHalf HilbertWaveDensity HilbertWaveFrequency HilbertWaveLemma
set_option maxHeartbeats 1500000

noncomputable def mainWave (α a L:ℝ) : ℝ :=
  if a=0 then if α=1/2 then 1/Real.sqrt Real.pi else G α*(L+κ α)
  else (2*B α a*phase L a).re

noncomputable def waveScale (α a L:ℝ) : ℝ :=
  if α=1/2 then 1 else if a=0 then 1+L else 1+min L (1/a)

theorem phase_eq (L a:ℝ) : phase L a=Complex.exp (((a*L:ℝ):ℂ)*I) := by unfold phase;congr 1;push_cast;ring

theorem scaled_real (α a:ℝ) (hα:1/2≤α) (j:ℕ) (ha:0<a)
    (H:(DualHahnCore.q α (a^2) j:ℂ)=((1/Real.sqrt (X α j):ℝ):ℂ)*(principal α a j+conj (principal α a j))) :
    Real.sqrt (X α j)*DualHahnCore.q α (a^2) j=(2*B α a*phase (Real.log (X α j)) a*(1+E α j a)).re := by
  have Hq:=HilbertWaveEntryPointwise.q_scaled α j a hα H
  have Hr:=congrArg Complex.re Hq
  rw [HilbertWaveEntryPointwise.E_false] at Hr
  change Real.sqrt (X α j)*DualHahnCore.q α (a^2) j=_ at Hr
  simp only [Complex.add_re,Complex.conj_re] at Hr
  rw [show HilbertActualWaveError.X α j=X α j from rfl] at Hr
  rw [Hr]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

theorem positive_wave_error_general (α A:ℝ) (hα:1/2<α) (hA:0<A) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,∀ a∈Ioc 0 A,
      |Real.sqrt (X α j)*DualHahnCore.q α (a^2) j-mainWave α a (Real.log (X α j))|≤C*waveScale α a (Real.log (X α j))/(X α j)^2 := by
  obtain ⟨D,hD,HD⟩:=wave_lemma α hα.le
  obtain ⟨K,hK,HK⟩:=B_pole_decomposition α A hα
  obtain ⟨M,hM,HM⟩:=uniform_real_wave_bound α A hα
  let C0:=1+D*(1+A)^5
  let C:=C0*(M+2*(K*A+|G α/2|))
  have hC0:0<C0:=by dsimp [C0];positivity
  have HX:Tendsto (X α) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  have Hwin:∀ᶠ j:ℕ in atTop,A≤2*(X α j)^(1/8:ℝ) := by
    have H:=(tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp HX
    filter_upwards [H.eventually_ge_atTop A] with j hj
    change A≤(X α j)^(1/8:ℝ) at hj
    linarith
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [HD,Hwin,HX.eventually_ge_atTop 1,HilbertWaveLocalSmooth.error_smooth_index α] with j Hj hw hX Hsm a ha
  let N:=X α j
  let L:=Real.log N
  let S:=1+min L (1/a)
  have hp:0<N:=by dsimp [N];linarith
  have hL:0≤L:=Real.log_nonneg hX
  have hS:1≤S:=by dsimp [S];linarith [le_min hL (div_nonneg zero_le_one ha.1.le)]
  have Ebd (x:ℝ) (hx:x∈Icc 0 A) (i:ℕ) (hi:i≤5):‖iteratedDeriv i (E α j) x‖≤C0/N^2 := by
    have H:=Hj.1 x (by rw [abs_of_nonneg hx.1];exact hx.2.trans hw) i hi
    rw [abs_of_nonneg hx.1] at H
    refine H.trans ?_
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    dsimp [C0]
    have Hpow:=pow_le_pow_left₀ (show 0≤1+x by linarith [hx.1]) (show 1+x≤1+A by linarith [hx.2]) 5
    linarith [mul_le_mul_of_nonneg_left Hpow hD]
  have Ediff (x:ℝ) (hx:x∈Icc 0 A):DifferentiableAt ℝ (E α j) x:=by
    apply (Hsm x ?_).differentiableAt (by norm_num)
    change |x|<3*N^(1/8:ℝ)
    rw [abs_of_nonneg hx.1]
    exact (hx.2.trans hw).trans_lt (by nlinarith [Real.rpow_pos_of_pos hp (1/8:ℝ)])
  have HE:‖E α j a-E α j 0‖≤(C0/N^2)*a:=by
    have H:=(convex_Icc (0:ℝ) A).norm_image_sub_le_of_norm_deriv_le Ediff
      (fun z hz=>by simpa only [iteratedDeriv_one] using Ebd z hz 1 (by norm_num)) 
      (show 0∈Icc (0:ℝ) A from ⟨le_rfl,hA.le⟩) (show a∈Icc 0 A from ⟨ha.1.le,ha.2⟩)
    simpa [Real.norm_eq_abs,abs_of_nonneg ha.1.le] using H
  have H0:(E α j 0).im=0:=by
    have H:=congrArg Complex.im (Hj.2.1 0);simp at H;linarith
  have HI:|(E α j a).im|≤(C0/N^2)*a:=by
    have H:=Complex.abs_im_le_norm (E α j a-E α j 0)
    rw [Complex.sub_im,H0,sub_zero] at H
    exact H.trans HE
  have HR:|(E α j a).re|≤C0/N^2:=
    (Complex.abs_re_le_norm _).trans (by simpa only [iteratedDeriv_zero] using Ebd a ⟨ha.1.le,ha.2⟩ 0 (by norm_num))
  let Z:=2*B α a*phase L a
  have HZr:|Z.re|≤M*S:=by
    have H:=HM a ha L hL 0 le_rfl
    simpa [Z,phase_eq,S,add_zero] using H
  have HB:‖B α a‖≤K+|G α/2|/a:=by
    have H:=HK a ha
    have J:=norm_add_le (B α a-((G α/2:ℝ):ℂ)/((a:ℂ)*I)) (((G α/2:ℝ):ℂ)/((a:ℂ)*I))
    rw [sub_add_cancel,norm_div,norm_mul,norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha.1] at J
    exact J.trans (add_le_add_right H _)
  have HZi:|Z.im|≤2*(K+|G α/2|/a):=(Complex.abs_im_le_norm _).trans (by
    dsimp [Z];rw [norm_mul,norm_mul,phase_norm,mul_one];norm_num;exact HB)
  have Hscaled:=scaled_real α a hα.le j ha.1 (Hj.2.2 a ha.1 (ha.2.trans hw))
  have HS:waveScale α a L=S:=by simp only [waveScale,if_neg (ne_of_gt hα),if_neg ha.1.ne',S]
  change |Real.sqrt N*DualHahnCore.q α (a^2) j-mainWave α a L|≤_
  rw [HS,mainWave,if_neg ha.1.ne',Hscaled]
  change |(Z*(1+E α j a)).re-Z.re|≤_
  rw [mul_add,mul_one,Complex.add_re,add_sub_cancel_left,Complex.mul_re]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  have H1:=mul_le_mul HZr HR (abs_nonneg _) (by positivity : 0≤M*S)
  have H2:=mul_le_mul HZi HI (abs_nonneg _) (by have := div_nonneg (abs_nonneg (G α/2)) ha.1.le; positivity : 0≤2*(K+|G α/2|/a))
  refine (add_le_add H1 H2).trans ?_
  have Hmul:2*(K+|G α/2|/a)*(C0/N^2*a)=2*(K*a+|G α/2|)*(C0/N^2):=by field_simp [ha.1.ne',hp.ne'] <;> ring
  rw [Hmul]
  have H3:2*(K*a+|G α/2|)*(C0/N^2)≤2*(K*A+|G α/2|)*(C0/N^2)*S:=by
    have H4:2*(K*a+|G α/2|)*(C0/N^2)≤2*(K*A+|G α/2|)*(C0/N^2) := by gcongr;exact ha.2
    exact H4.trans (le_mul_of_one_le_right (by positivity) hS)
  exact (add_le_add_left H3 _).trans_eq (by dsimp [C];ring)

#print axioms phase_eq
#print axioms scaled_real
#print axioms positive_wave_error_general
end Hilbert18UniformWave
