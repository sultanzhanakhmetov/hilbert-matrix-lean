import Hilbert18CriticalData
import Hilbert18EigenQuantization
open Set Filter
open scoped Topology
namespace Hilbert18FixedRootLimit
open Hilbert18CriticalData Hilbert18EigenQuantization Hilbert18GridCount Hilbert18GridIndex Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18Statement Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

noncomputable def freqNat (α:ℝ) (n k:ℕ):ℝ:=
  if h:k<Fintype.card (Fin n) then freqAt α n ⟨k,h⟩ else 0

noncomputable def rho (α:ℝ) (k:ℕ):ℝ:=Hilbert18PhaseLabels.center (k:ℤ)-theta α 0

theorem fixed_root_limit (α:ℝ) (ha:1/2≤α) (k:ℕ):
    Tendsto (fun n:ℕ=>(Real.log (anchor α n)+ell α)*freqNat α n k) atTop (𝓝 (rho α k)) := by
  let A:ℝ:=1
  let B:=Real.pi*A+2
  have hA:0<A:=by norm_num
  have hB:0<B:=by dsimp [B];positivity
  obtain ⟨D,hD,HD⟩:=root_cos_bound α B ha hB
  obtain ⟨C,hC,HC⟩:=theta_slope_bound α B ha
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  have Hm:∀ᶠ n:ℕ in atTop,k < mCount α A n:=by
    filter_upwards [HL.eventually_ge_atTop ((k:ℝ)+1)] with n Hn
    have H:(k:ℝ)+1≤A*Real.log (anchor α n):=by simpa [A] using Hn
    have h0:0≤A*Real.log (anchor α n):=by linarith [Nat.cast_nonneg (α:=ℝ) k]
    have HH:k+1 ≤ mCount α A n:=(Nat.le_floor_iff h0).2 (by exact_mod_cast H)
    omega
  have Hfull:∀ᶠ n:ℕ in atTop,
      let L:=Real.log (anchor α n)
      let x:=freqNat α n k
      0≤x ∧ x≤B ∧ x≤(2*Real.pi*((k:ℝ)+2))/L ∧
      |L*x+theta α x-Hilbert18PhaseLabels.center (k:ℤ)|≤Real.pi/2*(D/(anchor α n)^2):=by
    filter_upwards [Hm,grid_index α A ha hA,HD,HL.eventually_ge_atTop (2*C+1),(anchor_tendsto α).eventually_ge_atTop 1] with n hm HG Hn hL hN
    obtain ⟨Hiff,Hcard,Hlabel⟩:=HG
    have hk:k<Fintype.card (Fin n):=hm.trans_le Hcard
    let i:Fin (Fintype.card (Fin n)):=⟨k,hk⟩
    let L:=Real.log (anchor α n)
    let x:=freqAt α n i
    have Hmem:x∈Icc 0 B:=((Hiff i).mpr hm).1
    have hL':2*C+1≤L:=hL
    have hLp:0<L:=by linarith
    have Hcos:=Hn x Hmem (U_zero_freq α n ha (by linarith) i)
    have Hlab:=Hlabel i hm
    have Hnear:=near_label (phaseL α L x) _ Hcos
    have Hdist:=center_distance (phaseL α L x)
    rw [Hlab] at Hnear Hdist
    have Hθ0:-(Real.pi/2)≤phaseL α L 0:=by simp [phaseL,theta_zero];split_ifs <;> linarith [Real.pi_pos]
    have Hlower:=phase_lower_lipschitz α L B C ha (by linarith) HC 0 x ⟨le_rfl,hB.le⟩ Hmem Hmem.1
    have Hx:x≤2*Real.pi*((k:ℝ)+2)/L:=by
      apply (le_div_iff₀ hLp).mpr
      unfold Hilbert18PhaseLabels.center i at Hdist
      push_cast at Hdist
      rw [sub_zero] at Hlower
      nlinarith [(abs_le.mp Hdist).2,Hθ0,Real.pi_pos]
    dsimp only
    rw [freqNat,dif_pos hk]
    exact ⟨Hmem.1,Hmem.2,Hx,Hnear⟩
  have Hx:Tendsto (fun n:ℕ=>freqNat α n k) atTop (𝓝 0):=by
    have Hbound:Tendsto (fun n:ℕ=>2*Real.pi*((k:ℝ)+2)/Real.log (anchor α n)) atTop (𝓝 0):=by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp HL).const_mul (2*Real.pi*((k:ℝ)+2))
    apply squeeze_zero' _ _ Hbound
    · filter_upwards [Hfull] with n hn;exact hn.1
    · filter_upwards [Hfull] with n hn;exact hn.2.2.1
  have Hphase:Tendsto (fun n:ℕ=>Real.log (anchor α n)*freqNat α n k+theta α (freqNat α n k)) atTop (𝓝 (Hilbert18PhaseLabels.center (k:ℤ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have HE:=((tendsto_inv_atTop_zero.comp (anchor_tendsto α)).pow 2).const_mul (Real.pi/2*D)
    have HE':Tendsto (fun n:ℕ=>Real.pi/2*(D/(anchor α n)^2)) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow,mul_assoc] using HE
    filter_upwards [Hfull,HE'.eventually_lt_const hε] with n Hn Hε
    rw [Real.dist_eq]
    exact Hn.2.2.2.trans_lt Hε
  have Htheta:Continuous (theta α):=by
    exact (show Differentiable ℝ (theta α) from fun x=>(Hilbert18PhaseSlope.theta_deriv α x ha).differentiableAt).continuous
  have Hθ:=Htheta.continuousAt.tendsto.comp Hx
  have HH:=Hphase.sub Hθ
  have Hfreq:Tendsto (fun n:ℕ=>Real.log (anchor α n)*freqNat α n k) atTop (𝓝 (rho α k)):=by
    simpa [rho,Function.comp_def] using HH
  have Hextra:=Hx.const_mul (ell α)
  have Htot:=Hfreq.add Hextra
  simpa only [mul_zero,add_zero,← add_mul] using Htot

#print axioms fixed_root_limit
end Hilbert18FixedRootLimit
