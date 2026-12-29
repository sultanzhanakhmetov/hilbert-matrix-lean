import Verified16
import Article18
import FullStrip
import PaperEndpoints

-- Paper-level endpoints, in addition to the checks in Article18.
#print axioms UniformAudit.uniform_quantization
#print axioms FullStrip.whole_identity
#print axioms PaperEndpoints.half_constant
#print axioms PaperEndpoints.negative_branch
#print axioms PaperEndpoints.phase_intervals
#print axioms Hilbert18OrdinaryPhase.ordinary_rule
#print axioms Hilbert18RankFrequency.numerical_rank_frequency

open Filter Set
open scoped Topology
namespace MovingIndex
open Hilbert18FixedRootLimit Hilbert18EigenQuantization Hilbert18GridIndex Hilbert18GridCount Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18Statement HilbertTailFinal HilbertPivotLogBounds Hilbert18EigenLipschitz
set_option maxHeartbeats 1800000

noncomputable def lambdaNat (α : ℝ) (n k : ℕ) : ℝ :=
  if h : k < Fintype.card (Fin n) then lambda n α ⟨k,h⟩ else 0

/-- The paper's one-based index is k n + 1. Both extensions by zero are eventually unused. -/
theorem moving_limit (α t : ℝ) (ha : 1/2 ≤ α) (ht : 0 < t) (k : ℕ → ℕ)
    (hk : Tendsto (fun n => ((k n : ℝ)+1) / Real.log (anchor α n)) atTop (𝓝 t)) :
    (∀ᶠ n in atTop, k n < Fintype.card (Fin n)) ∧
    Tendsto (fun n => freqNat α n (k n)) atTop (𝓝 (Real.pi*t)) ∧
    Tendsto (fun n => lambdaNat α n (k n)) atTop (𝓝 (Real.pi/Real.cosh (Real.pi^2*t))) := by
  let A := t+1
  let B := Real.pi*A+2
  let L := fun n => Real.log (anchor α n)
  have hp : 0 < A := by unfold A; linarith
  have HL := Real.tendsto_log_atTop.comp (anchor_tendsto α)
  have Hc : Continuous (theta α) := by rw [show theta α = phaseL α 0 by ext x; simp [phaseL]]; exact phaseL_continuous α 0 ha
  obtain ⟨M,HM⟩ := isCompact_Icc.exists_bound_of_continuousOn Hc.continuousOn (s:=Icc 0 B)
  have H : ∀ᶠ n in atTop, k n < Fintype.card (Fin n) ∧
      |freqNat α n (k n) - Real.pi * (((k n:ℝ)+1) / L n)| ≤ (M+Real.pi)/L n := by
    filter_upwards [hk.eventually (gt_mem_nhds (show t < A by unfold A; linarith)),
      HL.eventually_gt_atTop 0, grid_index α A ha hp] with n hn hl g
    have hL : 0 < L n := hl
    have hm : k n + 1 ≤ mCount α A n := by
      apply (Nat.le_floor_iff (mul_nonneg hp.le hL.le)).2
      push_cast
      exact ((div_lt_iff₀ hL).mp hn).le
    have hi : k n < Fintype.card (Fin n) := lt_of_lt_of_le hm g.2.1
    let i : Fin (Fintype.card (Fin n)) := ⟨k n,hi⟩
    have hm' : i.val < mCount α A n := hm
    have hh := HM _ (((g.1 i).mpr hm').1)
    rw [Real.norm_eq_abs] at hh
    have hd := center_distance (phaseL α (L n) (freqAt α n i))
    rw [show label (phaseL α (L n) (freqAt α n i)) = (k n:ℤ) from g.2.2 i hm'] at hd
    unfold phaseL Hilbert18PhaseLabels.center at hd
    push_cast at hd
    refine ⟨hi,?_⟩
    rw [freqNat,dif_pos hi,← mul_div_assoc,show freqAt α n ⟨k n,hi⟩ - Real.pi * ((k n:ℝ)+1) / L n = (freqAt α n i * L n - Real.pi * ((k n:ℝ)+1)) / L n by rw [sub_div,mul_div_cancel_right₀ _ hL.ne'],abs_div,abs_of_pos hL]
    apply div_le_div_of_nonneg_right _ hL.le
    change |freqAt α n i * L n - Real.pi * ((k n:ℝ)+1)| ≤ _
    exact abs_le.mpr (by constructor <;> nlinarith [(abs_le.mp hh).1,(abs_le.mp hh).2,
      (abs_le.mp hd).1,(abs_le.mp hd).2,Real.pi_pos])
  have H0 : Tendsto (fun n => (M+Real.pi)/L n) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp HL).const_mul (M+Real.pi)
  have Hf : Tendsto (fun n => freqNat α n (k n)) atTop (𝓝 (Real.pi*t)) := by
    have hs : Tendsto (fun n => freqNat α n (k n) - Real.pi * (((k n:ℝ)+1) / L n)) atTop (𝓝 0) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto (fun n => -((M+Real.pi)/L n)) atTop (𝓝 0) by simpa using H0.neg) H0
      · exact H.mono fun _ h => (abs_le.mp h.2).1
      · exact H.mono fun _ h => (abs_le.mp h.2).2
    simpa [L] using hs.add (hk.const_mul Real.pi)
  refine ⟨H.mono fun _ h => h.1, Hf, ?_⟩
  have he : Continuous eigen := continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    (fun x => (Real.cosh_pos _).ne')
  rw [show Real.pi/Real.cosh (Real.pi^2*t) = eigen (Real.pi*t) by unfold eigen;rw [pow_two,mul_assoc]]
  apply (he.continuousAt.tendsto.comp Hf).congr'
  filter_upwards [H] with n hn
  simp only [Function.comp_apply,lambdaNat,freqNat,dif_pos hn.1]
  exact (eigen_at_freq α n ha _).symm

#print axioms moving_limit
end MovingIndex
