import Hilbert18GridIndex
import Hilbert18PhaseGridNat
open Set Filter
open scoped Topology
namespace Hilbert18Quantization
open Hilbert18GridIndex Hilbert18GridCount Hilbert18PhaseGrid Hilbert18PhaseGridNat Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18Statement HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

theorem actual_frequency_quantization (α A a0:ℝ) (ha:1/2≤α) (hA:0<A) (h0:Real.pi*A<a0):
    ∃ K>0,∀ᶠ n:ℕ in atTop,
      let L:=Real.log (anchor α n)
      let m:=mCount α A n
      m≤Fintype.card (Fin n) ∧
      ∀ i:Fin (Fintype.card (Fin n)),i.val<m→
      ∃! u:ℝ,u∈Ioo 0 a0 ∧ phaseL α L u=Hilbert18PhaseLabels.center (i.val:ℤ) ∧
        |freqAt α n i-u|≤K/((anchor α n)^2*L) := by
  let B:=Real.pi*A+2
  let Bmax:=max B a0
  have hB:0<B:=by dsimp [B];positivity
  have hBmax:0<Bmax:=hB.trans_le (le_max_left _ _)
  obtain ⟨K,hK,HK⟩:=thin_root_eventual α Bmax ha hBmax
  obtain ⟨C,hC,HC⟩:=theta_slope_bound α Bmax ha
  obtain ⟨L0,hL0,Hgrid⟩:=phase_grid_exists α A a0 ha hA h0
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  refine ⟨K,hK,?_⟩
  filter_upwards [grid_index α A ha hA,HK,Hlog.eventually_ge_atTop (max L0 (2*C+1)),(anchor_tendsto α).eventually_ge_atTop 1] with n Hindex Hthin hL hN
  let L:=Real.log (anchor α n)
  let m:=mCount α A n
  have hL0':L0≤L:=(le_max_left _ _).trans hL
  have hLp:0<L:=hL0.trans_le hL0'
  have hLC:2*C≤L:=by have H:2*C+1≤L:=(le_max_right _ _).trans hL;linarith
  dsimp only at Hindex
  obtain ⟨Hiff,Hcard,Hlabel⟩:=Hindex
  refine ⟨Hcard,?_⟩
  intro i hi
  have Hmem:freqAt α n i∈Icc 0 B:=(Hiff i).mpr hi |>.1
  have Hmem':freqAt α n i∈Icc 0 Bmax:=Icc_subset_Icc_right (le_max_left _ _) Hmem
  let k:=i.val+1
  have hk:1≤k:=by dsimp [k];omega
  have hk0:k≤m:=by dsimp [k];omega
  have hm:(m:ℝ)≤A*L:=Nat.floor_le (mul_nonneg hA.le hLp.le)
  obtain ⟨u,hu,Huniq⟩:=Hgrid L hL0' k hk ((by exact_mod_cast hk0 : (k:ℝ)≤m).trans hm)
  have Hu:phaseL α L u=Hilbert18PhaseLabels.center (i.val:ℤ):=by rw [hu.2];unfold Hilbert18PhaseLabels.center k;push_cast;ring
  have hu':u∈Icc 0 Bmax:=Icc_subset_Icc_right (le_max_right _ _) (Ioo_subset_Icc_self hu.1)
  have Hnear:=center_distance (phaseL α L (freqAt α n i))
  rw [Hlabel i hi,← Hu] at Hnear
  have Hτ:Real.cos (phaseL α L u)=0:=by rw [Hu];exact center_cos_zero _
  have Ht:=Hthin (freqAt α n i) Hmem' u hu' (U_zero_freq α n ha (by linarith) i) Hτ Hnear
  refine ⟨u,⟨hu.1,Hu,Ht⟩,?_⟩
  intro v hv
  apply Huniq v
  refine ⟨hv.1,?_⟩
  rw [hv.2.1]
  unfold Hilbert18PhaseLabels.center k
  push_cast
  ring

#print axioms actual_frequency_quantization
end Hilbert18Quantization
