import Hilbert18RankPhaseApprox
import Hilbert18RankLipschitz
open Filter Set
open scoped Topology
namespace Hilbert18XiGrowth
open Hilbert18RankPhaseApprox Hilbert18FirstProxy Hilbert18RelativeThreshold Hilbert18RankLipschitz Hilbert18PhaseRoots Hilbert18Statement HilbertPivotLogBounds HilbertTailFinal
set_option maxHeartbeats 1000000

theorem xi_growth (α ε:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1):
    ∃ C>0,∀ᶠ n:ℕ in atTop,
      |Xi α ε (Real.log (anchor α n))-
        ((g ε 0*Real.log (anchor α n)+theta α (g ε 0))/Real.pi+1/2)|≤C/Real.log (anchor α n) := by
  obtain ⟨K,hK,HK⟩:=threshold_approx α ε ha hε hε1
  let b:=g ε 1
  let a:=g ε 0
  have ha0:0<a:=g_pos ε 0 hε hε1
  obtain ⟨S,hS,HS⟩:=theta_slope_bound α b ha
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  refine ⟨(1+S)*K/Real.pi,by positivity,?_⟩
  filter_upwards [HK,HL.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with n Hn hL hn
  let L:=Real.log (anchor α n)
  let q:=g ε (proxy α L)
  have hL1:1≤L:=hL
  have hLp:0<L:=by linarith
  obtain ⟨_,hq,_,Hq,_⟩:=Hn (by omega)
  have hqa:q∈Icc 0 b:=⟨ha0.le.trans hq.1,hq.2⟩
  have hab:a∈Icc 0 b:=⟨ha0.le,hq.1.trans hq.2⟩
  have H:=phase_abs_lipschitz α b S L a q ha hLp.le hab hqa HS
  have H1:L+S≤(1+S)*L:=by nlinarith [mul_nonneg hS (sub_nonneg.mpr hL1)]
  change |q-a|≤K/L^2 at Hq
  have H2:=mul_le_mul H1 Hq (abs_nonneg _) (by positivity : 0≤(1+S)*L)
  unfold Xi
  rw [mul_comm (g ε 0) (Real.log (anchor α n))]
  change |phaseL α L q/Real.pi+1/2-(phaseL α L a/Real.pi+1/2)|≤(1+S)*K/Real.pi/L
  rw [show phaseL α L q/Real.pi+1/2-(phaseL α L a/Real.pi+1/2)=(phaseL α L q-phaseL α L a)/Real.pi by ring,abs_div,abs_of_pos Real.pi_pos]
  exact (div_le_div_of_nonneg_right (H.trans H2) Real.pi_pos.le).trans_eq (by field_simp [hLp.ne',Real.pi_ne_zero] <;> ring)

#print axioms xi_growth
end Hilbert18XiGrowth
