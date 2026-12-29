import Hilbert18ExplicitPhase
import Hilbert18PhaseRoots
import Hilbert18AmplitudeContinuous
import Hilbert18DeterminantUniform
open Filter Set Complex
open scoped Topology
namespace Hilbert18CosineUniform
open Hilbert18AmplitudeContinuous Hilbert18ExplicitPhase Hilbert18PhaseGammaRatio Hilbert18UniformWave Hilbert18UniformDeterminant Hilbert18UniformPositiveRate Hilbert18DeterminantUniform
open HilbertStatement HilbertRawAmplitude HilbertTailFinal HilbertPivotLogBounds PositiveHilbertFactor HilbertWaveFrequency
set_option maxHeartbeats 1500000

noncomputable def scale (α a:ℝ):ℝ:=if α=1/2 then 1 else a

theorem scaled_leading_cos (α a N:ℝ) (hα:1/2≤α) (ha:0<a):
    scale α a*(Real.exp (logConstant a α)*((a^2+1/4)/hY a (a^2)*leading α a (Real.log N)))=
      regularAmplitude α a*Real.cos (a*Real.log N+Hilbert18Statement.theta α a) := by
  have HL:Real.exp (logConstant a α)=L a α:=by unfold logConstant L;rw [if_neg ha.ne']
  have Hθ:unit (rawAmplitude a α)=ei (Hilbert18Statement.theta α a):=
    by rw [HilbertAmplitudeEquality.amplitude_eq a α ha];exact complexAmplitude_phase α a hα ha
  have Hz:rawAmplitude a α≠0:=by
    intro hz
    rw [hz,unit] at Hθ
    simp at Hθ
    exact ei_nonzero _ Hθ.symm
  have Hraw:rawAmplitude a α=(‖rawAmplitude a α‖:ℂ)*ei (Hilbert18Statement.theta α a):=by
    unfold unit at Hθ
    have H: (‖rawAmplitude a α‖:ℂ)≠0:=by exact_mod_cast norm_ne_zero_iff.mpr Hz
    exact (div_eq_iff H).mp Hθ |>.trans (mul_comm _ _)
  have H0:Real.exp (logConstant a α)*((a^2+1/4)/hY a (a^2)*leading α a (Real.log N))=(rawAmplitude a α*phase (Real.log N) a).re:=by
    rw [HL,leading,if_neg ha.ne',← raw_phase a α N]
    unfold HilbertLeadingSum.angle
    ring
  rw [H0,Hraw,mul_assoc,Hilbert18UniformWave.phase_eq]
  have E:ei (Hilbert18Statement.theta α a)*cexp (↑(a*Real.log N)*I)=ei (a*Real.log N+Hilbert18Statement.theta α a):=by rw [ei_add,mul_comm];rfl
  rw [E,regularAmplitude_eq α a hα ha]
  unfold ei scale
  rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.exp_ofReal_mul_I_re]
  ring

theorem scale_mul_wave_le (α a L A:ℝ) (ha:0<a) (hA:a≤A) (hL:0≤L):
    scale α a*waveScale α a L≤1+A := by
  unfold scale waveScale
  by_cases h:α=1/2
  · rw [if_pos h,if_pos h];nlinarith
  rw [if_neg h,if_neg h,if_neg ha.ne']
  have H:=min_le_right L (1/a)
  have H':a*min L (1/a)≤1:= (mul_le_mul_of_nonneg_left H ha.le).trans_eq (by field_simp)
  nlinarith

theorem scaled_cos_uniform (α A:ℝ) (hα:1/2≤α) (hA:0<A):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 A,
    let N:=anchor α n
    |scale α a*N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-
      regularAmplitude α a*Real.cos (a*Real.log N+Hilbert18Statement.theta α a)|≤C/N^2 := by
  obtain ⟨D,hD,HD⟩:=actual_det_uniform α A hα hA
  refine ⟨D*(1+A),by positivity,?_⟩
  filter_upwards [HD,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn hN
  let N:=anchor α n
  have hp:0<N:=by linarith
  let f:=fun a:ℝ=>scale α a*N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-regularAmplitude α a*Real.cos (a*Real.log N+Hilbert18Statement.theta α a)
  have HC:ContinuousOn f (Icc 0 A):=by
    have Hscale:Continuous (scale α):=by unfold scale;split_ifs <;> fun_prop
    have Hpow:Continuous (fun a:ℝ=>N^(-exponent a)):=by simp_rw [Real.rpow_def_of_pos hp];unfold exponent;fun_prop
    have Hdet:Continuous (fun a:ℝ=>detHilbert n α (Real.cosh (Real.pi*a))):=by unfold detHilbert;fun_prop
    have Hθ:=Hilbert18PhaseRoots.phaseL_continuous α (Real.log N) hα
    exact ((Hscale.mul Hpow).mul Hdet).continuousOn.sub ((regularAmplitude_cont α A hα hA).mul (by simpa [Function.comp_def,Hilbert18PhaseRoots.phaseL,mul_comm] using (Real.continuous_cos.comp Hθ).continuousOn))
  have HC' : IsClosed {a∈Icc 0 A | |f a|≤D*(1+A)/N^2}:=isClosed_Icc.isClosed_le HC.abs continuousOn_const
  have Hpos:Ioo 0 A⊆{a∈Icc 0 A | |f a|≤D*(1+A)/N^2}:=by
    intro a ha
    have hmem:=Ioo_subset_Icc_self ha
    refine ⟨hmem,?_⟩
    have HS:0≤scale α a:=by unfold scale;split_ifs <;> linarith [ha.1]
    have H:=Hn a hmem
    have HC0:=scale_mul_wave_le α a (Real.log N) A ha.1 ha.2.le (Real.log_nonneg hN)
    have Hmul:=mul_le_mul_of_nonneg_left H HS
    change |f a|≤_
    unfold f
    rw [← scaled_leading_cos α a N hα ha.1]
    rw [mul_assoc,← mul_sub,abs_mul,abs_of_nonneg HS]
    exact Hmul.trans (by calc
      _ = D*(scale α a*waveScale α a (Real.log N))/N^2:=by ring
      _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HC0 hD.le) (sq_nonneg _))
  have Hclosed:=HC'.closure_subset_iff.mpr Hpos
  rw [closure_Ioo hA.ne] at Hclosed
  exact fun a ha=>(Hclosed ha).2

#print axioms scaled_leading_cos
#print axioms scale_mul_wave_le
#print axioms scaled_cos_uniform
end Hilbert18CosineUniform
