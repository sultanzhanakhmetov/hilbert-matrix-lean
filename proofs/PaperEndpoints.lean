import Hilbert18GridIndex
import Hilbert18AllBetaBelow
import Hilbert18CriticalData
open Filter Set
open scoped Topology
namespace PaperEndpoints
open Hilbert18GridIndex Hilbert18GridCount Hilbert18PhaseRoots Hilbert18PhaseLabels
  Hilbert18RootCountProduct Hilbert18FrequencyZeros Hilbert18CosineRootControl
  HilbertTailFinal HilbertPivotLogBounds HilbertStatement Hilbert18BarnesImaginary
  Hilbert18CriticalData HilbertCriticalConstants
set_option maxHeartbeats 1800000

theorem half_constant :
    2*K (1/2) = (2:ℝ)^((3:ℝ)/4)*Real.pi^((3:ℝ)/2)*
    Real.exp (9/2*(deriv riemannZeta (-1)).re)/(Real.Gamma (1/4))^2 := by
  rw [← HilbertClosedConstantC0.C0_closed]
  unfold K
  rw [mul_div_cancel₀ _ (by norm_num), regularAmplitude_zero _ le_rfl]
  simp [div_eq_mul_inv]

theorem negative_branch (β α:ℝ) (hb:β≤ -1) (ha:1/2≤α) :
    let u:=frequency (-β)
    Tendsto (fun n:ℕ => (detHilbert n α β:ℂ)/
      ((anchor α n)^(1/8+u^2/2):ℝ)/Cbarnes α (1+(u:ℂ)*Complex.I)) atTop (𝓝 1) := by
  have hu : 0≤frequency (-β) ∧ Hilbert18MinusKernel.beta (frequency (-β))=β := by
    rcases hb.eq_or_lt with h|h
    · subst β
      simp [frequency,Hilbert18MinusKernel.beta]
    · have h' : 1< -β := by linarith
      exact ⟨(frequency_pos h').le,by unfold Hilbert18MinusKernel.beta; rw [frequency_cosh h',neg_neg]⟩
  have H:=Hilbert18AllBetaBelow.minus_centered _ α hu.1 ha
  rw [hu.2] at H
  exact H

/-- Membership in the closed pi/4 interval is exactly equality of indices.
    Frequencies are listed with multiplicities. -/
theorem phase_intervals (α A:ℝ) (ha:1/2≤α) (hA:0<A) :
    ∀ᶠ n:ℕ in atTop,
    let m:=mCount α A n
    let F:=fun i=>phaseL α (Real.log (anchor α n)) (freqAt α n i)
    m≤Fintype.card (Fin n) ∧
    ∀ i:Fin (Fintype.card (Fin n)),∀ j:Fin m,
      (freqAt α n i∈Icc 0 (Real.pi*A+2) ∧
       |F i-Hilbert18PhaseLabels.center (j.val:ℤ)|≤Real.pi/4 ↔ i.val=j.val) := by
  let B:=Real.pi*A+2
  obtain ⟨D,hD,HD⟩:=root_cos_bound α B ha (by dsimp [B]; positivity)
  have HS:∀ᶠ n:ℕ in atTop,D/(anchor α n)^2<1/2:=by
    have Ht:=((tendsto_inv_atTop_zero.comp (anchor_tendsto α)).pow 2).const_mul D
    have Hlim:Tendsto (fun n:ℕ=>D/(anchor α n)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using Ht
    exact Hlim.eventually_lt_const (by norm_num)
  filter_upwards [grid_index α A ha hA,HD,HS,(anchor_tendsto α).eventually_gt_atTop 0] with n hg hc hs hn
  dsimp only at hg ⊢
  obtain ⟨hi,hm,hl⟩:=hg
  refine ⟨hm,?_⟩
  intro i j
  let t:=phaseL α (Real.log (anchor α n)) (freqAt α n i)
  constructor
  · rintro ⟨hin,hd⟩
    change |t-Hilbert18PhaseLabels.center (j.val:ℤ)|≤Real.pi/4 at hd
    unfold Hilbert18PhaseLabels.center at hd
    push_cast at hd
    have h := abs_le.mp hd
    have hj:(j.val:ℝ)+1 ≤ mCount α A n:=by exact_mod_cast j.isLt
    have he:i.val < mCount α A n:=(hi i).mp ⟨hin,show t≤_ by
      nlinarith [mul_le_mul_of_nonneg_right hj Real.pi_pos.le,Real.pi_pos,h.2]⟩
    have hlabel:label t=(j.val:ℤ):=by
      unfold label
      apply Int.floor_eq_iff.mpr
      push_cast
      constructor
      · apply (le_div_iff₀ Real.pi_pos).mpr
        linarith [Real.pi_pos,h.1]
      · apply (div_lt_iff₀ Real.pi_pos).mpr
        linarith [Real.pi_pos,h.2]
    exact_mod_cast (hl i he).symm.trans hlabel
  · intro hij
    have he:i.val < mCount α A n:=by rw [hij]; exact j.isLt
    have hin:=((hi i).mpr he).1
    have hb:=near_label _ _ (hc _ hin (U_zero_freq α n ha hn i))
    rw [hl i he,hij] at hb
    exact ⟨hin,hb.trans (by nlinarith [Real.pi_pos])⟩

#print axioms half_constant
#print axioms negative_branch
#print axioms phase_intervals
end PaperEndpoints
