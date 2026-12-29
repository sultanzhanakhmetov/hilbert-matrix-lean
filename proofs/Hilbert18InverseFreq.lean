import Hilbert18FixedRootResidual
import Hilbert18InverseResidual
import Hilbert18PhaseEta
open Set Filter
open scoped Topology
namespace Hilbert18InverseFreq
open Hilbert18FixedRootResidual Hilbert18FixedRootLimit Hilbert18InverseResidual Hilbert18PhaseEta Hilbert18CriticalData Hilbert18Statement HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 950000

theorem freq_expansion (α:ℝ)(ha:1/2≤α)(k:ℕ):
    ∃ C≥0,∀ᶠ n:ℕ in atTop,
      let T:=Real.log (anchor α n)+ell α
      |freqNat α n k-(rho α k/T-eta α*(rho α k)^3/T^4)|≤C/T^6:=by
  obtain ⟨M,hM,HM⟩:=fixed_freq_upper α ha k
  obtain ⟨D,hD,HD⟩:=fixed_phase_error α ha k
  obtain ⟨E,hE,HE⟩:=explicit_quintic α ha
  let C:=3840*D+E*M^5
  let R:=rho α k
  refine ⟨C+|eta α| *(C+|eta α| *M^3)*(M^2+M*|R| +R^2),by dsimp [C];positivity,?_⟩
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [HM,HD,Hlog.eventually_ge_atTop (2+2*|ell α| +2*M),(anchor_tendsto α).eventually_ge_atTop 1] with n Hm Hn hL hN
  let N:=anchor α n
  let L:=Real.log N
  let T:=L+ell α
  let x:=freqNat α n k
  change 2+2*|ell α| +2*M≤L at hL
  have hLp:0<L:=by linarith [abs_nonneg (ell α)]
  have hT:1≤T:=by dsimp [T];linarith [neg_abs_le (ell α),abs_nonneg (ell α)]
  have hTp:0<T:=by linarith
  have hTm:M≤T:=by dsimp [T];linarith [neg_abs_le (ell α),abs_nonneg (ell α)]
  have hT2:T≤2*L:=by dsimp [T];linarith [le_abs_self (ell α)]
  have hx:0≤x:=Hm.1
  have HB:T*x≤M:=Hm.2
  have Hx:x≤M/T:=(le_div_iff₀ hTp).mpr (by linarith)
  have hx1:x≤1:=Hx.trans ((div_le_one hTp).mpr hTm)
  have H0:=HE x ⟨hx,hx1⟩
  have H1:|L*x+theta α x-Hilbert18PhaseLabels.center (k:ℤ)|≤D/N^2:=Hn.2
  have Hpow:L^5≤120*N:=by
    have H:=Real.pow_div_factorial_le_exp L hLp.le 5
    norm_num at H
    rw [show Real.exp L=N by dsimp [L];exact Real.exp_log (by linarith)] at H
    linarith
  have Hpow2:T^5≤3840*N^2:=by
    have H:=pow_le_pow_left₀ hTp.le hT2 5
    nlinarith [mul_le_mul_of_nonneg_left Hpow (show 0≤(32:ℝ) by norm_num),show N≤N^2 by nlinarith]
  have HND:D/N^2≤3840*D/T^5:=by
    apply (div_le_div_iff₀ (by positivity :0<N^2) (pow_pos hTp _)).mpr
    nlinarith [mul_le_mul_of_nonneg_left Hpow2 hD.le]
  have HX5:x^5≤M^5/T^5:=by
    exact (pow_le_pow_left₀ hx Hx 5).trans_eq (by rw [div_pow])
  have Herr:|T*x+eta α*x^3-R|≤C/T^5:=by
    have E0:T*x+eta α*x^3-R=(L*x+theta α x-Hilbert18PhaseLabels.center (k:ℤ))-
      (theta α x-theta α 0-ell α*x-eta α*x^3):=by unfold T R rho;ring
    rw [E0]
    refine (abs_sub _ _).trans ((add_le_add H1 H0).trans ?_)
    refine (add_le_add HND (mul_le_mul_of_nonneg_left HX5 hE)).trans_eq ?_
    unfold C
    ring
  exact inverse_residual T x R (eta α) C M hT hx hM.le (by dsimp [C];positivity) HB Herr

#print axioms freq_expansion
end Hilbert18InverseFreq
