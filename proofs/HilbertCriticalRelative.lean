import HilbertCriticalGeneralMain
import HilbertCriticalHalfMain
open Filter Set
open scoped Topology
namespace HilbertCriticalRelative
open HilbertCriticalGeneralMain HilbertCriticalHalfMain HilbertCriticalConstants HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertActualTailOperator HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1500000

theorem G_pos (α:ℝ) (hα:1/2<α):0<G α:=by
  unfold G
  exact div_pos (Real.Gamma_pos_of_pos (by linarith)) (mul_pos Real.pi_pos (Real.Gamma_pos_of_pos (by linarith)))

theorem general_critical_relative (α:ℝ) (hα:1/2<α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    let Y:=Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2)
    |N^(3/8:ℝ)*detHilbert n α 1/Y-1|≤C/N^2 := by
  obtain ⟨C,hC,HC⟩:=general_critical α hα
  let K:=Tcrit (α-1/2)*G α
  have hK:0<K:=mul_pos (Tcrit_pos _) (G_pos α hα)
  let s:=κ α+3*Real.log 2
  refine ⟨2*C/K,by positivity,?_⟩
  have Hlog:Tendsto (fun n:ℕ=>Real.log (anchor α n)) atTop atTop:=Real.tendsto_log_atTop.comp (HilbertPivotLogBounds.anchor_tendsto α)
  filter_upwards [HC,Hlog.eventually_ge_atTop (1+2*|s|),(HilbertPivotLogBounds.anchor_tendsto α).eventually_ge_atTop 1] with n Hn hn hN
  let N:=anchor α n
  let Y:=K*(Real.log N+s)
  have hlog:=Real.log_nonneg hN
  have hs:1+Real.log N≤2*(Real.log N+s):=by linarith [neg_abs_le s]
  have hY:0<Y:=mul_pos hK (by linarith)
  change |N^(3/8:ℝ)*detHilbert n α 1/(Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2))-1|≤_
  have E : Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2)=Y:=by dsimp [Y,K,s];ring
  change |N^(3/8:ℝ)*detHilbert n α 1-Tcrit (α-1/2)*G α*(Real.log N+κ α+3*Real.log 2)|≤C*(1+Real.log N)/N^2 at Hn
  rw [E] at Hn
  rw [E]
  rw [show N^(3/8:ℝ)*detHilbert n α 1/Y-1=(N^(3/8:ℝ)*detHilbert n α 1-Y)/Y by field_simp [hY.ne'],abs_div,abs_of_pos hY]
  apply (div_le_iff₀ hY).mpr
  apply Hn.trans
  rw [show 2*C/K/N^2*Y=(C/N^2)*(2*(Real.log N+s)) by dsimp [Y];field_simp [hK.ne',show N≠0 by linarith] <;> ring]
  rw [show C*(1+Real.log N)/N^2=(C/N^2)*(1+Real.log N) by ring]
  exact mul_le_mul_of_nonneg_left hs (by positivity)

theorem half_critical_relative :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor (1/2) n
    |N^(3/8:ℝ)*detHilbert n (1/2) 1/(Tcrit 0/Real.sqrt Real.pi)-1|≤C/N^2 := by
  obtain ⟨C,hC,HC⟩:=half_critical
  let Y:=Tcrit 0/Real.sqrt Real.pi
  have hY:0<Y:=div_pos (Tcrit_pos _) (Real.sqrt_pos.mpr Real.pi_pos)
  refine ⟨C/Y,by positivity,?_⟩
  filter_upwards [HC] with n hn
  let N:=anchor (1/2) n
  change |N^(3/8:ℝ)*detHilbert n (1/2) 1/Y-1|≤_
  rw [show N^(3/8:ℝ)*detHilbert n (1/2) 1/Y-1=(N^(3/8:ℝ)*detHilbert n (1/2) 1-Y)/Y by field_simp [hY.ne'],abs_div,abs_of_pos hY]
  exact (div_le_div_of_nonneg_right hn hY.le).trans_eq (by ring)

#print axioms G_pos
#print axioms general_critical_relative
#print axioms half_critical_relative
end HilbertCriticalRelative
