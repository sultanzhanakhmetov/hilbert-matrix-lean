import Hilbert18TransitionMain
open Filter Set
open scoped Topology
namespace Hilbert18TransitionUnscaled
open Hilbert18TransitionMain Hilbert18AmplitudeLogQuad Hilbert18CriticalData Hilbert18AmplitudeContinuous Hilbert18CosineUniform Hilbert18DeterminantUniform Hilbert18UniformPositiveRate Hilbert18UniformWave HilbertStatement HilbertTailFinal Hilbert18Statement HilbertPivotLogBounds Hilbert18UniformDeterminant
set_option maxHeartbeats 900000

noncomputable def U (α:ℝ)(n:ℕ)(a:ℝ):ℝ:=
  (anchor α n)^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))

noncomputable def target (α L a:ℝ):ℝ:=
  regularAmplitude α 0*(if α=1/2 then Real.cos (a*(L+ell α)) else (L+ell α)*Real.sinc (a*(L+ell α)))

theorem target_pos_eq (α a L:ℝ)(ha:0<a)(hL:0<L+ell α):
    scale α a*target α L a=
    regularAmplitude α 0*(if α=1/2 then Real.cos (a*(L+ell α)) else Real.sin (a*(L+ell α))):=by
  unfold scale target
  by_cases h:α=1/2
  · rw [if_pos h,if_pos h,if_pos h,one_mul]
  · rw [if_neg h,if_neg h,if_neg h,Real.sinc_of_ne_zero (mul_ne_zero ha.ne' hL.ne')]
    field_simp [ha.ne',hL.ne']

theorem unscaled_error (α:ℝ)(hα:1/2≤α):
    ∃ C>0,∃ D>0,∀ᶠ n:ℕ in atTop,∀ a∈Ioc (0:ℝ) 1,
    let N:=anchor α n
    let L:=Real.log N
    |U α n a-target α L a|≤
    (if α=1/2 then C*a^2+D/N^2 else C*a+D*(1+L)/N^2):=by
  obtain ⟨C,hC,HC⟩:=main_bound α hα
  obtain ⟨D,hD,HD⟩:=actual_det_uniform α 1 hα (by norm_num)
  refine ⟨C+1,by positivity,D,hD,?_⟩
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [HD,Hlog.eventually_ge_atTop (1+|ell α|)] with n Hn hn a ha
  let N:=anchor α n
  let L:=Real.log N
  change 1+|ell α|≤L at hn
  have hL:0<L+ell α:=by linarith [neg_abs_le (ell α),abs_nonneg (ell α)]
  let Y:=Real.exp (logConstant a α)*((a^2+1/4)/PositiveHilbertFactor.hY a (a^2)*leading α a L)
  have H:=Hn a ⟨ha.1.le,ha.2⟩
  change |U α n a-Y|≤D*waveScale α a L/N^2 at H
  have E:scale α a*Y=regularAmplitude α a*Real.cos (a*L+Hilbert18Statement.theta α a):=scaled_leading_cos α a N hα ha.1
  have HT:=target_pos_eq α a L ha.1 hL
  have HE:scale α a*(Y-target α L a)=regularAmplitude α a*Real.cos (a*L+Hilbert18Statement.theta α a)-
      regularAmplitude α 0*(if α=1/2 then Real.cos (a*(L+ell α)) else Real.sin (a*(L+ell α))):=by rw [mul_sub,E,HT]
  have HH:=HC a ha L
  rw [← HE,abs_mul] at HH
  have Hsum:|U α n a-target α L a|≤|U α n a-Y|+|Y-target α L a|:=by
    rw [show U α n a-target α L a=(U α n a-Y)+(Y-target α L a) by ring]
    exact abs_add_le _ _
  change |U α n a-target α L a|≤(if α=1/2 then (C+1)*a^2+D/N^2 else (C+1)*a+D*(1+L)/N^2)
  by_cases h:α=1/2
  · rw [scale,if_pos h,abs_one,one_mul] at HH
    rw [waveScale,if_pos h,mul_one] at H
    rw [if_pos h]
    linarith [sq_nonneg a]
  · rw [scale,if_neg h,abs_of_pos ha.1] at HH
    have Hsmall:|Y-target α L a|≤C*a:=by
      apply (mul_le_mul_iff_right₀ ha.1).mp
      nlinarith only [HH]
    rw [waveScale,if_neg h,if_neg ha.1.ne'] at H
    rw [if_neg h]
    have HW:D*(1+min L (1/a))/N^2≤D*(1+L)/N^2:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add_left (min_le_left _ _) 1) hD.le) (sq_nonneg N)
    linarith [ha.1.le]

#print axioms target_pos_eq
#print axioms unscaled_error
end Hilbert18TransitionUnscaled
