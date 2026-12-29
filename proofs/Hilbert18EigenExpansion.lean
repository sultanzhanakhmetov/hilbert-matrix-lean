import Hilbert18EigenExpansionAlgebra
import Hilbert18InverseFreq
import Hilbert18PolygammaZeta
open Filter Set
open scoped Topology
namespace Hilbert18EigenExpansion
open Hilbert18EigenExpansionAlgebra Hilbert18InverseFreq Hilbert18FixedRootLimit Hilbert18FixedRootResidual Hilbert18PhaseEta Hilbert18CriticalData Hilbert18Statement Hilbert18SortedSpectrum Hilbert18EigenQuantization Hilbert18EigenLipschitz HilbertTailFinal HilbertPivotLogBounds Hilbert18PolygammaZeta HilbertCriticalRegularAmplitude
set_option maxHeartbeats 850000

noncomputable def lambdaNat (α:ℝ)(n k:ℕ):ℝ:=
  if h:k<Fintype.card (Fin n) then lambda n α ⟨k,h⟩ else 0

theorem eigen_expansion (α:ℝ)(ha:1/2≤α)(k:ℕ):
    ∃ C≥0,∀ᶠ n:ℕ in atTop,
      let T:=Real.log (anchor α n)+ell α
      let ρ:=rho α k
      |lambdaNat α n k-(Real.pi-Real.pi^3*ρ^2/(2*T^2)+5*Real.pi^5*ρ^4/(24*T^4)+Real.pi^3*eta α*ρ^4/T^5)|≤C/T^6:=by
  obtain ⟨C,hC,HC⟩:=freq_expansion α ha k
  obtain ⟨M,hM,HM⟩:=fixed_freq_upper α ha k
  let ρ:=rho α k
  let K:=Kbound ρ (eta α) C M
  refine ⟨K,by dsimp [K,Kbound];positivity,?_⟩
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [HC,HM,Hlog.eventually_ge_atTop (2+|ell α|+Real.pi*M),eventually_ge_atTop (k+1)] with n Hn Hm hL hn
  let T:=Real.log (anchor α n)+ell α
  let x:=freqNat α n k
  have ht:1≤T:=by dsimp [T];change 2+|ell α|+Real.pi*M≤Real.log (anchor α n) at hL;linarith [neg_abs_le (ell α),mul_pos Real.pi_pos hM]
  have hb:Real.pi*M≤T:=by dsimp [T];change 2+|ell α|+Real.pi*M≤Real.log (anchor α n) at hL;linarith [neg_abs_le (ell α)]
  have Hsmall:|Real.pi*x|≤1:=by
    rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le Hm.1)]
    have Hx:x≤M/T:=(le_div_iff₀ (lt_of_lt_of_le zero_lt_one ht)).mpr (by linarith [Hm.2])
    apply (mul_le_mul_of_nonneg_left Hx Real.pi_pos.le).trans
    rw [← mul_div_assoc]
    exact (div_le_one (lt_of_lt_of_le zero_lt_one ht)).mpr hb
  have hk:k<Fintype.card (Fin n):=by simpa using Nat.lt_of_succ_le hn
  have Hlam:lambdaNat α n k=eigen x:=by
    unfold lambdaNat x freqNat
    rw [dif_pos hk,dif_pos hk,eigen_at_freq α n ha]
  rw [show lambdaNat α n k=eigen x from Hlam]
  exact eigen_expand_algebra T x ρ (eta α) C M ht Hm.1 hM.le hC Hm.2 Hsmall Hn

theorem ordinary_ell:ell 1=Real.eulerMascheroniConstant+9*Real.log 2:=by
  unfold ell
  rw [if_neg (by norm_num: (1:ℝ)≠1/2),show (1:ℝ)-1/2=1/2 by norm_num]
  linarith [psi_one,HilbertCriticalGammaDerivative.digamma_half_relation]

theorem ordinary_eta:eta 1= -19*ζ3/3:=by
  unfold eta
  rw [if_neg (by norm_num:(1:ℝ)≠1/2),show (1:ℝ)-1/2=1/2 by norm_num,psi2_half]
  ring

theorem rho_formula (α:ℝ)(k:ℕ):
    rho α k=((k:ℝ)+1-(if α=1/2 then 1/2 else 0))*Real.pi:=by
  unfold rho Hilbert18PhaseLabels.center
  rw [theta_zero]
  push_cast
  split_ifs <;> ring

#print axioms eigen_expansion
#print axioms ordinary_ell
#print axioms ordinary_eta
#print axioms rho_formula
end Hilbert18EigenExpansion
