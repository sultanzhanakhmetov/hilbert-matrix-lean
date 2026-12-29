import Hilbert18FixedRootLimit
open Set Filter
open scoped Topology
namespace Hilbert18FixedRootResidual
open Hilbert18FixedRootLimit Hilbert18GridCount Hilbert18GridIndex Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18Statement Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros HilbertTailFinal HilbertPivotLogBounds Hilbert18CriticalData
set_option maxHeartbeats 900000

theorem fixed_phase_error (α:ℝ)(ha:1/2≤α)(k:ℕ):
    ∃ C>0,∀ᶠ n:ℕ in atTop,
      let N:=anchor α n
      let L:=Real.log N
      let x:=freqNat α n k
      0≤x ∧ |L*x+theta α x-Hilbert18PhaseLabels.center (k:ℤ)|≤C/N^2:=by
  let A:ℝ:=1
  let B:=Real.pi*A+2
  have hA:0<A:=by norm_num
  have hB:0<B:=by dsimp [B];positivity
  obtain ⟨D,hD,HD⟩:=root_cos_bound α B ha hB
  refine ⟨Real.pi/2*D,by positivity,?_⟩
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  have Hm:∀ᶠ n:ℕ in atTop,k < mCount α A n:=by
    filter_upwards [HL.eventually_ge_atTop ((k:ℝ)+1)] with n Hn
    have H:(k:ℝ)+1≤A*Real.log (anchor α n):=by simpa [A] using Hn
    have h0:0≤A*Real.log (anchor α n):=by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have HH:k+1 ≤ mCount α A n:=(Nat.le_floor_iff h0).2 (by exact_mod_cast H)
    omega
  filter_upwards [Hm,grid_index α A ha hA,HD,(anchor_tendsto α).eventually_ge_atTop 1] with n hm HG Hn hN
  obtain ⟨Hiff,Hcard,Hlabel⟩:=HG
  have hk:k<Fintype.card (Fin n):=hm.trans_le Hcard
  let i:Fin (Fintype.card (Fin n)):=⟨k,hk⟩
  let L:=Real.log (anchor α n)
  let x:=freqAt α n i
  have Hmem:x∈Icc 0 B:=((Hiff i).mpr hm).1
  have Hcos:=Hn x Hmem (U_zero_freq α n ha (by linarith) i)
  have Hlab:=Hlabel i hm
  have Hnear:=near_label (phaseL α L x) _ Hcos
  rw [Hlab] at Hnear
  dsimp only
  rw [freqNat,dif_pos hk]
  exact ⟨Hmem.1,Hnear.trans_eq (by ring)⟩

theorem fixed_freq_upper (α:ℝ)(ha:1/2≤α)(k:ℕ):
    ∃ M>0,∀ᶠ n:ℕ in atTop, 0≤freqNat α n k ∧ (Real.log (anchor α n)+ell α)*freqNat α n k≤M:=by
  have H:=fixed_root_limit α ha k
  obtain ⟨C,hC,HC⟩:=fixed_phase_error α ha k
  refine ⟨|rho α k|+1,by positivity,?_⟩
  filter_upwards [HC,H.eventually_lt_const (show rho α k < |rho α k|+1 by linarith [le_abs_self (rho α k)])] with n Hn Hbound
  exact ⟨Hn.1,Hbound.le⟩

#print axioms fixed_phase_error
#print axioms fixed_freq_upper
end Hilbert18FixedRootResidual
