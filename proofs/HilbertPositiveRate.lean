import HilbertPositiveLogRate
open Filter Set
open scoped Topology
namespace HilbertPositiveRate
open HilbertPositiveLogRate HilbertPositivePivot HilbertStatement HilbertTailFinal
  HilbertPivotLogBounds PositiveDeterminantAsymptotic
set_option maxHeartbeats 1500000

/-- The positive-factor asymptotic (5.6): relative error of order N⁻². -/
theorem positive_rate (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |(positiveGram a α n).det/
      (N^(v0 a)*Real.exp (Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2)))-1|≤C/N^2 := by
  obtain ⟨D,hD,HD⟩:=positive_log_rate a α ha hα
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [HD,(anchor_tendsto α).eventually_ge_atTop (D+1)] with n Hn hN
  let N:=anchor α n
  let K:=Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2)
  let e:=Real.log (positiveGram a α n).det-v0 a*Real.log N-K
  have hp:0<N:=by dsimp [N];linarith
  have Hsmall:|e|≤1 := Hn.trans (by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    dsimp [N] at hp ⊢
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr (show D+1≤anchor α n from hN))])
  have HE : Real.exp e=(positiveGram a α n).det/(N^(v0 a)*Real.exp K) := by
    unfold e
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log (positive_det_pos a α ha hα n),Real.rpow_def_of_pos hp]
    rw [mul_comm (Real.log N)]
    ring
  have H := Real.abs_exp_sub_one_le Hsmall
  rw [HE] at H
  exact H.trans ((mul_le_mul_of_nonneg_left Hn (by norm_num:0≤(2:ℝ))).trans_eq (by ring))

#print axioms positive_rate
end HilbertPositiveRate
