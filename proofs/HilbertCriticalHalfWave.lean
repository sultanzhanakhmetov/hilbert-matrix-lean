import HilbertAmplitudeEquality
import HilbertWaveLocalSmooth
import HilbertWaveLemma
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCriticalHalfWave
open HilbertAmplitudeSimplify HilbertAmplitudeEquality HilbertWaveDensity HilbertWaveFrequency HilbertWaveLemma
set_option maxHeartbeats 1500000

noncomputable def Bh (x:ℝ) : ℂ :=
  Complex.exp (((x*Real.log 4:ℝ):ℂ)*I)/(2*Gamma ((1/2:ℂ)+(x:ℂ)*I))

theorem B_half_eq (x:ℝ) (hx:0<x) : B (1/2) x=Bh x := by
  rw [B_duplication _ _ hx,pow_two_phase]
  unfold Bh
  have HG : Gamma ((1/2:ℝ):ℂ)=(Real.sqrt Real.pi:ℂ) := by
    rw [show ((1/2:ℝ):ℂ)=(1/2:ℂ) by push_cast;ring,Gamma_one_half_eq,Real.sqrt_eq_rpow]
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast;ring,← ofReal_cpow Real.pi_pos.le]
  rw [HG]
  simp only [sub_self,ofReal_zero,zero_add]
  have hS:(Real.sqrt Real.pi:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 Real.pi_pos).ne'
  have hG : Gamma ((x:ℂ)*I)≠0 := Gamma_ne_zero (fun m hm=>by
    have H:=congrArg Complex.im hm
    simp at H
    linarith)
  set g := Gamma ((x:ℂ)*I)
  field_simp [hS,hG]

theorem Bh_zero : Bh 0=((1/(2*Real.sqrt Real.pi):ℝ):ℂ) := by
  unfold Bh
  simp only [zero_mul,ofReal_zero,Complex.exp_zero,add_zero]
  rw [Gamma_one_half_eq,Real.sqrt_eq_rpow]
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast;ring,← ofReal_cpow Real.pi_pos.le]
  push_cast
  rfl

theorem Bh_continuousAt : ContinuousAt Bh 0 := by
  have HG : ContinuousAt (fun x:ℝ=>Gamma ((1/2:ℂ)+(x:ℂ)*I)) 0 := by
    apply (Complex.differentiableAt_Gamma _ (fun m hm=>?_)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun x:ℝ=>(1/2:ℂ)+(x:ℂ)*I) 0)
    have H:=congrArg Complex.re hm
    simp at H
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  apply ContinuousAt.div (by fun_prop : ContinuousAt (fun x:ℝ=>Complex.exp (((x*Real.log 4:ℝ):ℂ)*I)) 0) (HG.const_mul 2)
  simp only [ofReal_zero,zero_mul,add_zero]
  exact mul_ne_zero (by norm_num) (Gamma_ne_zero_of_re_pos (by norm_num))

theorem half_wave_zero :
    ∃ C≥0,∀ᶠ j:ℕ in atTop,
      |Real.sqrt (X (1/2) j)*DualHahnCore.q (1/2) 0 j-1/Real.sqrt Real.pi|≤C/(X (1/2) j)^2 := by
  obtain ⟨C,hC,H⟩:=wave_lemma (1/2) (by norm_num)
  have hs:0<Real.sqrt Real.pi:=Real.sqrt_pos.2 Real.pi_pos
  refine ⟨C/Real.sqrt Real.pi,by positivity,?_⟩
  filter_upwards [H,HilbertWaveLocalSmooth.error_smooth_index (1/2)] with j hj hsm
  let Xj:=X (1/2) j
  have hp:0<Xj:=by dsimp [Xj,X];positivity
  have Hsm:ContinuousAt (E (1/2) j) 0:=by
    exact (hsm 0 (by simpa [Xj,X] using (show 0<3*Xj^(1/8:ℝ) by positivity))).continuousAt
  let P:=fun x:ℝ=>Bh x*phase (Real.log Xj) x*(1+E (1/2) j x)
  have Hcont:ContinuousAt P 0:=((Bh_continuousAt.mul ((phase_hasDeriv _ _).continuousAt)).mul (continuousAt_const.add Hsm))
  have Heq : (fun x:ℝ=>((Real.sqrt Xj*DualHahnCore.q (1/2) (x^2) j:ℝ):ℂ)) =ᶠ[𝓝[>] (0:ℝ)] (fun x=>P x+conj (P x)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show 0<2*Xj^(1/8:ℝ) by positivity))] with x hx hw
    have Hx:0<x:=hx
    have J:=hj.2.2 x Hx hw.le
    change (DualHahnCore.q (1/2) (x^2) j:ℂ)=_ at J
    push_cast
    rw [J]
    unfold HilbertWaveLemma.principal P
    rw [← B_amplitude,B_half_eq x Hx]
    have hS:(Real.sqrt Xj:ℂ)≠0:=ofReal_ne_zero.mpr (Real.sqrt_pos.2 hp).ne'
    rw [← mul_assoc]
    change (Real.sqrt Xj:ℂ)*((1/(Real.sqrt Xj:ℝ):ℝ):ℂ)*
      (Bh x*phase (Real.log Xj) x*(1+E (1/2) j x)+conj (Bh x*phase (Real.log Xj) x*(1+E (1/2) j x)))=_ 
    push_cast
    rw [show (Real.sqrt Xj:ℂ)*(1/(Real.sqrt Xj:ℂ))=1 by field_simp [hS],one_mul]
  have Hleft : ContinuousAt (fun x:ℝ=>((Real.sqrt Xj*DualHahnCore.q (1/2) (x^2) j:ℝ):ℂ)) 0 := by
    exact Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.mul ((DualHahnOrthogonality.q_continuous (1/2) j).continuousAt.comp (by fun_prop)))
  have Hright:ContinuousAt (fun x:ℝ=>P x+conj (P x)) 0:=Hcont.add (continuous_conj.continuousAt.comp Hcont)
  have J:=tendsto_nhds_unique (Hleft.tendsto.mono_left nhdsWithin_le_nhds)
    ((Hright.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).congr' Heq.symm)
  have JR:=congrArg Complex.re J
  simp only [P,Bh_zero,phase,ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,zero_mul,sub_zero,Complex.conj_re,zero_pow] at JR
  have HE: Real.sqrt Xj*DualHahnCore.q (1/2) 0 j=(1+(E (1/2) j 0).re)/Real.sqrt Real.pi := by
    simp only [zero_pow (by norm_num:2≠0)] at JR
    rw [JR]
    ring
  rw [HE,show (1+(E (1/2) j 0).re)/Real.sqrt Real.pi-1/Real.sqrt Real.pi=(E (1/2) j 0).re/Real.sqrt Real.pi by ring,abs_div,abs_of_pos hs]
  have Hb:=hj.1 0 (by simp only [abs_zero];change 0≤2*Xj^(1/8:ℝ);positivity) 0 (by norm_num)
  simp only [iteratedDeriv_zero,abs_zero,add_zero,one_pow,mul_one] at Hb
  exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm _).trans Hb) hs.le).trans_eq (by ring)

#print axioms B_half_eq
#print axioms Bh_zero
#print axioms Bh_continuousAt
#print axioms half_wave_zero
end HilbertCriticalHalfWave
