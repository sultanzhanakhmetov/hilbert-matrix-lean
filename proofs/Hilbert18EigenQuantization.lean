import Hilbert18Quantization
import Hilbert18EigenLipschitz
import Hilbert18GridSimplicity
open Filter Set
open scoped Topology
namespace Hilbert18EigenQuantization
open Hilbert18Quantization Hilbert18GridSimplicity Hilbert18EigenLipschitz Hilbert18GridIndex Hilbert18GridCount Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18Statement Hilbert18SortedSpectrum Hilbert18RelativeThreshold HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

theorem eigen_at_freq (α:ℝ) (n:ℕ) (ha:1/2≤α) (i:Fin (Fintype.card (Fin n))):
    lambda n α i=eigen (freqAt α n i) := by
  have H:=sorted_bounds n α ha i
  unfold eigen freqAt
  rw [cosh_freq _ H.1 H.2]
  field_simp [Real.pi_ne_zero,H.1.ne']

theorem actual_eigen_quantization (α A a0:ℝ) (ha:1/2≤α) (hA:0<A) (h0:Real.pi*A<a0):
    ∃ K>0,∀ᶠ n:ℕ in atTop,
      let L:=Real.log (anchor α n)
      let m:=mCount α A n
      m≤Fintype.card (Fin n) ∧
      ∀ i:Fin (Fintype.card (Fin n)),i.val<m→
      (∀ j:Fin (Fintype.card (Fin n)),lambda n α j=lambda n α i→j=i) ∧
      ∃! u:ℝ,u∈Ioo 0 a0 ∧ phaseL α L u=Hilbert18PhaseLabels.center (i.val:ℤ) ∧
        |freqAt α n i-u|≤K/((anchor α n)^2*L) ∧
        |lambda n α i-eigen u|≤K*(i.val+1:ℝ)/((anchor α n)^2*L^2) := by
  let B:=Real.pi*A+2
  let Bmax:=max B a0
  have hB:0<B:=by dsimp [B];positivity
  have hBmax:0<Bmax:=hB.trans_le (le_max_left _ _)
  obtain ⟨C,hC,HC⟩:=theta_slope_bound α Bmax ha
  obtain ⟨K,hK,HK⟩:=actual_frequency_quantization α A a0 ha hA h0
  let K0:=K+3*Real.pi^4*K
  refine ⟨K0,by dsimp [K0];positivity,?_⟩
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [HK,grid_index α A ha hA,simple_eigenvalue_eventual α A ha hA,Hlog.eventually_ge_atTop (2*C+1),(anchor_tendsto α).eventually_ge_atTop 1] with n HQ HG HS hL hN
  let L:=Real.log (anchor α n)
  let m:=mCount α A n
  have hL':2*C+1≤L:=hL
  have hLp:0<L:=by linarith
  have hNp:0<anchor α n:=by linarith
  have hLC:2*C≤L:=by linarith
  have Hφ0:phaseL α L 0≥ -(Real.pi/2):=by simp [phaseL,theta_zero];split_ifs <;> linarith [Real.pi_pos]
  obtain ⟨Hcard,HQ1⟩:=HQ
  obtain ⟨Hiff,_,Hlabel⟩:=HG
  refine ⟨Hcard,?_⟩
  intro i hi
  refine ⟨HS i hi,?_⟩
  obtain ⟨u,hu,Huniq⟩:=HQ1 i hi
  have Hmem:freqAt α n i∈Icc 0 B:=(Hiff i).mpr hi |>.1
  have Hmem':freqAt α n i∈Icc 0 Bmax:=Icc_subset_Icc_right (le_max_left _ _) Hmem
  have hu':u∈Icc 0 Bmax:=Icc_subset_Icc_right (le_max_right _ _) (Ioo_subset_Icc_self hu.1)
  let k:ℝ:=(i.val:ℝ)+1
  have hk:1≤k:=by dsimp [k];linarith [Nat.cast_nonneg (α:=ℝ) i.val]
  have hk0:0≤k:=by linarith
  have Hnear:=center_distance (phaseL α L (freqAt α n i))
  rw [Hlabel i hi] at Hnear
  have Hxu:=phase_lower_lipschitz α L Bmax C ha hLC HC 0 u ⟨le_rfl,hBmax.le⟩ hu' hu'.1
  have Hxr:=phase_lower_lipschitz α L Bmax C ha hLC HC 0 (freqAt α n i) ⟨le_rfl,hBmax.le⟩ Hmem' Hmem'.1
  rw [sub_zero,hu.2.1] at Hxu
  rw [sub_zero] at Hxr
  have Hτ:Hilbert18PhaseLabels.center (i.val:ℤ)=(k-1/2)*Real.pi:=by unfold Hilbert18PhaseLabels.center k;push_cast;ring
  rw [Hτ] at Hnear Hxu
  let M:=3*Real.pi*k/L
  have Hru:u≤M:=by
    dsimp [M]
    apply (le_div_iff₀ hLp).mpr
    nlinarith [Hxu,Hφ0,mul_nonneg Real.pi_pos.le hk0]
  have Hrr:freqAt α n i≤M:=by
    dsimp [M]
    apply (le_div_iff₀ hLp).mpr
    nlinarith [Hxr,Hφ0,(abs_le.mp Hnear).2,mul_nonneg Real.pi_pos.le (show 0≤k-1 by linarith)]
  have Hdiff:=eigen_diff (freqAt α n i) u M ⟨Hmem'.1,Hrr⟩ ⟨hu'.1,Hru⟩
  rw [← eigen_at_freq α n ha i] at Hdiff
  have Hfreq : |freqAt α n i-u|≤K/((anchor α n)^2*L):=hu.2.2
  have Herror:|lambda n α i-eigen u|≤K0*k/((anchor α n)^2*L^2):=by
    refine Hdiff.trans ((mul_le_mul_of_nonneg_left Hfreq (by dsimp [M];positivity)).trans ?_)
    calc
      _ = (3*Real.pi^4*K)*k/((anchor α n)^2*L^2):=by dsimp [M];field_simp [hLp.ne',hNp.ne'] <;> ring
      _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [K0];linarith) hk0) (by positivity)
  have HK':K≤K0:=by dsimp [K0];nlinarith [show 0≤3*Real.pi^4*K by positivity]
  refine ⟨u,⟨hu.1,hu.2.1,hu.2.2.trans (div_le_div_of_nonneg_right HK' (by positivity)),Herror⟩,?_⟩
  intro v hv
  -- The phase equation itself has at most one solution on the compact interval.
  have hv':v∈Icc 0 Bmax:=Icc_subset_Icc_right (le_max_right _ _) (Ioo_subset_Icc_self hv.1)
  exact (phase_strict_mono α L Bmax C ha hLp hLC HC).injOn hv' hu' (hv.2.1.trans hu.2.1.symm)

#print axioms eigen_at_freq
#print axioms actual_eigen_quantization
end Hilbert18EigenQuantization
