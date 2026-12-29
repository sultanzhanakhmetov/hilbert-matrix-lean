import Hilbert18CosineUniform
import Hilbert18ThinRoots
import Hilbert18RootCountProduct
open Filter Set
open scoped Topology
namespace Hilbert18CosineRootControl
open Hilbert18CosineUniform Hilbert18RootCountProduct Hilbert18AmplitudeContinuous Hilbert18PhaseRoots Hilbert18ThinRoots HilbertTailFinal HilbertPivotLogBounds Hilbert18Statement Hilbert18PhaseSlope
set_option maxHeartbeats 1500000

theorem amplitude_lower (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∃ c>0,∀ a∈Icc 0 B,c≤regularAmplitude α a := by
  obtain ⟨x,hx,H⟩:=(isCompact_Icc : IsCompact (Icc (0:ℝ) B)).exists_isMinOn (nonempty_Icc.mpr hB.le) (regularAmplitude_cont α B ha hB)
  exact ⟨regularAmplitude α x,regularAmplitude_pos α x ha,fun a ha=>H ha⟩

theorem root_cos_bound (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 B,U α n a=0 →
      |Real.cos (phaseL α (Real.log (anchor α n)) a)|≤C/(anchor α n)^2 := by
  obtain ⟨c,hc,HC⟩:=amplitude_lower α B ha hB
  obtain ⟨D,hD,HD⟩:=scaled_cos_uniform α B ha hB
  refine ⟨D/c,by positivity,?_⟩
  filter_upwards [HD] with n Hn a hmem hzero
  have H:=Hn a hmem
  change |U α n a-regularAmplitude α a*Real.cos (a*Real.log (anchor α n)+theta α a)|≤D/(anchor α n)^2 at H
  rw [hzero,zero_sub,abs_neg,abs_mul,abs_of_pos (regularAmplitude_pos α a ha)] at H
  have H' : c*|Real.cos (a*Real.log (anchor α n)+theta α a)|≤D/(anchor α n)^2:=
    (mul_le_mul_of_nonneg_right (HC a hmem) (abs_nonneg _)).trans H
  unfold phaseL
  rw [mul_comm (Real.log (anchor α n))]
  rw [show D/c/(anchor α n)^2=D/(anchor α n)^2/c by ring]
  exact (le_div_iff₀ hc).mpr (by rwa [mul_comm])

theorem thin_root_eventual (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∃ K>0,∀ᶠ n:ℕ in atTop,∀ r∈Icc 0 B,∀ u∈Icc 0 B,
      U α n r=0 → Real.cos (phaseL α (Real.log (anchor α n)) u)=0 →
      |phaseL α (Real.log (anchor α n)) r-phaseL α (Real.log (anchor α n)) u|≤Real.pi/2 →
      |r-u|≤K/((anchor α n)^2*Real.log (anchor α n)) := by
  obtain ⟨D,hD,HD⟩:=root_cos_bound α B ha hB
  obtain ⟨C,hC,HC⟩:=theta_slope_bound α B ha
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  refine ⟨Real.pi*D,by positivity,?_⟩
  filter_upwards [HD,Hlog.eventually_ge_atTop (2*C+1)] with n Hn hL r hr u hu hz hphase hnear
  change 2*C+1≤Real.log (anchor α n) at hL
  have hLp:0<Real.log (anchor α n):=by linarith
  exact (thin_root α _ B C r u _ ha hLp (by linarith) HC hr hu hphase hnear (Hn r hr hz)).trans_eq (by ring)

#print axioms amplitude_lower
#print axioms root_cos_bound
#print axioms thin_root_eventual
end Hilbert18CosineRootControl
