import Hilbert18EigenQuantization
import Hilbert18RankFrequency
open Filter Set
open scoped Topology
namespace Hilbert18FirstProxy
open Hilbert18EigenQuantization Hilbert18Quantization Hilbert18GridCount Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18RelativeRankFinal Hilbert18Statement HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000
noncomputable def proxy (α L:ℝ):ℝ:=by
  classical
  exact if h:∃ u∈Ioo (0:ℝ) 1,phaseL α L u=Real.pi/2 then Classical.choose h else 0

theorem proxy_spec (α L:ℝ) (h:∃ u∈Ioo (0:ℝ) 1,phaseL α L u=Real.pi/2):
    proxy α L∈Ioo 0 1 ∧ phaseL α L (proxy α L)=Real.pi/2 := by
  rw [proxy,dif_pos h]
  exact Classical.choose_spec h

theorem proxy_eventual (α:ℝ) (ha:1/2≤α):
    ∃ C>0,∃ K>0,∀ᶠ n:ℕ in atTop,∀ hn:0<n,
      let L:=Real.log (anchor α n)
      let p:=proxy α L
      let a:=freqAt α n (firstIndex n hn)
      p∈Ioo 0 1 ∧ a∈Icc 0 1 ∧ phaseL α L p=Real.pi/2 ∧
      p≤C/L ∧ a≤C/L ∧ |a-p|≤K/((anchor α n)^2*L) := by
  let A:ℝ:=1/(2*Real.pi)
  have hA:0<A:=by positivity
  have h0:Real.pi*A<1:=by dsimp [A];field_simp [Real.pi_ne_zero];norm_num
  obtain ⟨K,hK,HK⟩:=actual_frequency_quantization α A 1 ha hA h0
  obtain ⟨D,hD,HD⟩:=theta_slope_bound α 1 ha
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  let C:=2*Real.pi+K
  let T:=2*D+C+1/A+2
  refine ⟨C,by dsimp [C];positivity,K,hK,?_⟩
  filter_upwards [HK,HL.eventually_ge_atTop T,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn hL hN hn
  let L:=Real.log (anchor α n)
  have hLp:0<L:=by change T≤L at hL;dsimp [T,C] at hL;linarith [Real.pi_pos,show 0≤1/A by positivity]
  have hLC:2*D≤L:=by change T≤L at hL;dsimp [T,C] at hL;linarith [Real.pi_pos,show 0≤1/A by positivity]
  have hC1:C/L≤1:=by apply (div_le_one hLp).mpr;change T≤L at hL;dsimp [T] at hL;linarith [show 0≤1/A by positivity]
  have Hm:1≤mCount α A n:=by
    apply (Nat.le_floor_iff (mul_nonneg hA.le hLp.le)).mpr
    have H:1/A≤L:=by change T≤L at hL;dsimp [T,C] at hL;linarith [Real.pi_pos]
    have H1:1≤L*A:=(div_le_iff₀ hA).mp H
    simpa [mul_comm] using H1
  obtain ⟨_,Hn⟩:=Hn
  let i:=firstIndex n hn
  obtain ⟨u,hu,Huniq⟩:=Hn i (by simpa [i,firstIndex] using Hm)
  have Hphase:phaseL α L u=Real.pi/2:=by
    change phaseL α (Real.log (anchor α n)) u=_
    rw [hu.2.1]
    unfold Hilbert18PhaseLabels.center i firstIndex
    norm_num <;> ring
  have Hspec:=proxy_spec α L ⟨u,hu.1,Hphase⟩
  have He:proxy α L=u:=by
    apply (phase_strict_mono α L 1 D ha hLp hLC HD).injOn (Ioo_subset_Icc_self Hspec.1) (Ioo_subset_Icc_self hu.1)
    rw [Hspec.2,Hphase]
  have Hu:=phase_lower_lipschitz α L 1 D ha hLC HD 0 u (by norm_num) (Ioo_subset_Icc_self hu.1) hu.1.1.le
  rw [sub_zero,Hphase] at Hu
  have Hφ0:-(Real.pi/2)≤phaseL α L 0:=by simp [phaseL,theta_zero];split_ifs <;> linarith [Real.pi_pos]
  have Hbound:u≤2*Real.pi/L:=by apply (le_div_iff₀ hLp).mpr;nlinarith
  have Ha:freqAt α n i≤C/L:=by
    have Herr:|freqAt α n i-u|≤K/L:=hu.2.2.trans (by
      have Hden:L≤(anchor α n)^2*L:=by nlinarith [mul_le_mul_of_nonneg_right (show 1≤(anchor α n)^2 by nlinarith) hLp.le]
      exact div_le_div_of_nonneg_left hK.le hLp Hden)
    dsimp [C]
    rw [add_div]
    linarith [le_abs_self (freqAt α n i-u)]
  dsimp only
  rw [He]
  exact ⟨hu.1,⟨(freqAt_pos α n ha i).le,Ha.trans hC1⟩,Hphase,Hbound.trans (div_le_div_of_nonneg_right (by dsimp [C];linarith) hLp.le),Ha,hu.2.2⟩

#print axioms proxy_spec
#print axioms proxy_eventual
end Hilbert18FirstProxy
