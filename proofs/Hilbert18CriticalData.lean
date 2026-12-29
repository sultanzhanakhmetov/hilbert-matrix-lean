import Hilbert18AmplitudeContinuous
import Hilbert18PhaseSlope
import HilbertCriticalGeneralMain
import HilbertCriticalHalfMain
import HilbertClosedConstantC0
open Complex Set Filter
open scoped Topology
namespace Hilbert18CriticalData
open Hilbert18AmplitudeContinuous Hilbert18UniformPositiveRate Hilbert18PhaseSlope Hilbert18GammaPhase HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertCriticalConstants HilbertCriticalGammaDerivative HilbertCriticalHalfWave HilbertAmplitudeMoments HilbertStatement PositiveHilbertFactor HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

noncomputable def ell (α:ℝ):ℝ:=if α=1/2 then 7*Real.log 2+Real.eulerMascheroniConstant else 7*Real.log 2-ψ (α-1/2)
noncomputable def p (α:ℝ):ℝ:=if α=1/2 then 0 else 1
noncomputable def K (α:ℝ):ℝ:=regularAmplitude α 0/2

theorem psi_one : ψ 1 = -Real.eulerMascheroniConstant := by
  rw [ψ,Real.Gamma_one,div_one,Real.hasDerivAt_Gamma_one.deriv]

theorem gammaLogDeriv_zero (u:ℝ) (hu:0<u): (gammaLogDeriv u 0).re=ψ u := by
  unfold gammaLogDeriv ψ
  simp only [ofReal_zero,zero_mul,add_zero,gamma_deriv_real u hu,Gamma_ofReal,← ofReal_div,ofReal_re]

theorem slope_zero (α:ℝ) (ha:1/2≤α):thetaSlope α 0=ell α := by
  unfold thetaSlope ell
  rw [gammaLogDeriv_zero 1 (by norm_num),gammaLogDeriv_zero (1/2) (by norm_num)]
  rcases eq_or_lt_of_le ha with h|h
  · subst α
    simp only [sub_self,if_true]
    linarith [psi_one,digamma_half_relation]
  · rw [if_neg (sub_ne_zero.mpr h.ne'),if_neg h.ne',gammaLogDeriv_zero (α-1/2) (by linarith)]
    linarith [digamma_half_relation]

theorem regularB_zero (α:ℝ) (ha:1/2≤α):
    regularB α 0=(if α=1/2 then (1/Real.sqrt Real.pi) else G α)/2 := by
  rcases eq_or_lt_of_le ha with h|h
  · subst α
    rw [regularB,if_pos rfl,if_pos rfl,Bh_zero,norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    ring
  · rw [regularB,if_neg h.ne',if_neg h.ne',A_zero,norm_real,Real.norm_eq_abs,abs_of_pos (G_pos α h)]

theorem regularAmplitude_zero (α:ℝ) (ha:1/2≤α):
    regularAmplitude α 0=Tcrit (α-1/2)*(if α=1/2 then 1/Real.sqrt Real.pi else G α) := by
  rw [regularAmplitude,regularB_zero α ha,logConstant,if_pos rfl,critical_h]
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,zero_add,one_div,mul_one]
  rw [critical_hY]
  have Hs:Real.sqrt (Real.pi^2/8)>0:=by positivity
  have Hs2:Real.sqrt (Real.pi^2/8)^2=Real.pi^2/8:=Real.sq_sqrt (by positivity)
  unfold Tcrit
  rw [negative_moment,Real.exp_add (Lcrit+J 0 (α-1/2))]
  rw [← Hs2,Real.sqrt_sq Hs.le]
  field_simp [Hs.ne']
  <;> ring

theorem critical_relative (α:ℝ) (ha:1/2≤α):
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |N^(3/8:ℝ)*detHilbert n α 1/(2*K α*((Real.log N+ell α)^(p α)))-1|≤C/N^2 := by
  have Hk:0<2*K α:=by have H:=regularAmplitude_pos α 0 ha;unfold K;positivity
  have HE:2*K α=Tcrit (α-1/2)*(if α=1/2 then 1/Real.sqrt Real.pi else G α):=by unfold K;rw [mul_div_cancel₀ _ (by norm_num),regularAmplitude_zero α ha]
  rcases eq_or_lt_of_le ha with h|h
  · subst α
    obtain ⟨D,hD,HD⟩:=HilbertCriticalHalfMain.half_critical
    refine ⟨D/(2*K (1/2)),by positivity,?_⟩
    filter_upwards [HD,(anchor_tendsto (1/2)).eventually_ge_atTop 1] with n Hn hn
    dsimp only
    rw [p,if_pos rfl,Real.rpow_zero,mul_one,show 2*K (1/2)=Tcrit 0/Real.sqrt Real.pi by simpa [div_eq_mul_inv] using HE]
    have hb:0<Tcrit 0/Real.sqrt Real.pi:=div_pos (Tcrit_pos _) (by positivity)
    rw [div_sub_one hb.ne',abs_div,abs_of_pos hb]
    exact (div_le_div_of_nonneg_right Hn hb.le).trans_eq (by ring)
  · obtain ⟨D,hD,HD⟩:=HilbertCriticalGeneralMain.general_critical α h
    have HE':2*K α=Tcrit (α-1/2)*G α:=by rwa [if_neg h.ne'] at HE
    refine ⟨2*D/(2*K α),by positivity,?_⟩
    have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
    filter_upwards [HD,Hlog.eventually_ge_atTop (2+2*|ell α|)] with n Hn hn
    let N:=anchor α n
    let L:=Real.log N
    have hL:2+2*|ell α|≤L:=hn
    have hL':0<L+ell α:=by linarith [neg_abs_le (ell α),abs_nonneg (ell α)]
    have Hden:0<2*K α*(L+ell α):=mul_pos Hk hL'
    have Hmain:κ α+3*Real.log 2=ell α:=by unfold κ ell;rw [if_neg h.ne'];ring
    change |N^(3/8:ℝ)*detHilbert n α 1-Tcrit (α-1/2)*G α*(L+κ α+3*Real.log 2)|≤D*(1+L)/N^2 at Hn
    rw [← HE',show L+κ α+3*Real.log 2=L+ell α by linarith] at Hn
    change |N^(3/8:ℝ)*detHilbert n α 1/(2*K α*(L+ell α)^p α)-1|≤_
    rw [p,if_neg h.ne',Real.rpow_one,div_sub_one Hden.ne',abs_div,abs_of_pos Hden]
    apply (div_le_div_of_nonneg_right Hn Hden.le).trans
    have Hratio:(1+L)/(L+ell α)≤2:=(div_le_iff₀ hL').mpr (by linarith [neg_abs_le (ell α),abs_nonneg (ell α)])
    calc
      _ = D/(2*K α)*((1+L)/(L+ell α))/N^2:=by
        have Hk0:K α≠0:=by intro he;rw [he,mul_zero] at Hk;linarith
        field_simp [Hk0,hL'.ne'] <;> ring
      _ ≤ _:= (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hratio (by positivity)) (sq_nonneg N)).trans_eq (by dsimp [N];ring)

#print axioms psi_one
#print axioms gammaLogDeriv_zero
#print axioms slope_zero
#print axioms regularB_zero
#print axioms regularAmplitude_zero
#print axioms critical_relative
end Hilbert18CriticalData
