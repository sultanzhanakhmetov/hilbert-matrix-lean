import HilbertPivotLogStep
import HilbertPivotTelescope
import HilbertAnchorLog
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPositiveLogRate
open HilbertPivotLogStep HilbertPivotTelescope HilbertAnchorLog HilbertHalflineVector
  HilbertReciprocalCoercivity HilbertKernelRegularity HilbertTailFinal HilbertPivotColumn HilbertPivotLogBounds
  HilbertPivotGeometry PositiveDeterminantAsymptotic HilbertStatement ReferenceLinearTrace
set_option maxHeartbeats 1500000

theorem positive_log_rate (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
      |Real.log (positiveGram a α n).det-v0 a*Real.log (anchor α n)-
        (Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2))|≤C/(anchor α n)^2 := by
  let u:=shifted a 0 (by norm_num)
  let T:=Ring.inverse (Khalf a α hα)
  let r:=kernel a 0-⟪u,T u⟫_ℝ
  let f:=fun n:ℕ=>Real.log (positiveGram a α n).det
  let g:=fun n:ℕ=>f n+r*Real.log (anchor α n)
  obtain ⟨C,hC,HC⟩:=log_step a α ha hα
  have HG : ∀ᶠ n:ℕ in atTop,|g (n+1)-g n|≤C/(anchor α n)^3 := by
    filter_upwards [HC,(anchor_tendsto α).eventually_gt_atTop 0] with n Hn hN
    have Hlog : Real.log (anchor α (n+1))-Real.log (anchor α n)=ell (anchor α n) := by
      unfold ell
      rw [anchor_next,Real.log_div (by positivity) hN.ne']
    have E :g (n+1)-g n=f (n+1)-f n+r*ell (anchor α n) := by
      dsimp [g];rw [← Hlog];ring
    rw [E]
    exact Hn
  obtain ⟨L,HL,Hrate⟩:=telescoping g α C hC.le HG
  have Hl : Tendsto (fun n:ℕ=>f n+r*Real.log (n:ℝ)) atTop (𝓝 L) := by
    have HZ := (anchor_log_shift α).const_mul r
    have HE := HL.sub HZ
    have H : Tendsto (fun n:ℕ=>g n-r*(Real.log (anchor α n)-Real.log (n:ℝ))) atTop (𝓝 L) := by simpa using HE
    apply H.congr
    intro n
    dsimp [g]
    ring
  have H := log_coeff_unique f r (v0 a) L (Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2)) Hl (positive_logdet_limit a α ha hα)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [Hrate] with n hn
  change |g n-L|≤_ at hn
  rw [H.2] at hn
  change |f n+r*Real.log (anchor α n)-(Lstar a (Real.cosh (Real.pi*a))+J a (α-1/2))|≤_ at hn
  rw [H.1,neg_mul,← sub_eq_add_neg] at hn
  exact hn

#print axioms positive_log_rate
end HilbertPositiveLogRate
