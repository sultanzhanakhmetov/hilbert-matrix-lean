import HilbertPivotSecondOrder
import HilbertAnalytic
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotLogStep
open HilbertPivotSecondOrder HilbertPivotLogBounds HilbertPivotGeometry HilbertTailFinal
  HilbertHalflineVector HilbertReciprocalCoercivity HilbertKernelRegularity PositiveDeterminantAsymptotic
  HilbertPositivePivot HilbertAnalytic
set_option maxHeartbeats 1500000

theorem log_step (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    let u:=shifted a 0 (by norm_num)
    let T:=Ring.inverse (Khalf a α hα)
    let r:=kernel a 0-⟪u,T u⟫_ℝ
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |Real.log (positiveGram a α (n+1)).det-Real.log (positiveGram a α n).det+r*ell N|≤C/N^3 := by
  dsimp only
  let u:=shifted a 0 (by norm_num)
  let T:=Ring.inverse (Khalf a α hα)
  let r:=kernel a 0-⟪u,T u⟫_ℝ
  obtain ⟨A,hA,HA⟩:=second_order a α ha hα
  let B:=|r|+r^2/2+8*A
  let C:=1+8*A+(r^2/2+8*A)*(B+|r|)/2+2*B^3
  have hB:0<B:=by dsimp [B];positivity
  have hC:0<C:=by dsimp [C];positivity
  have Hsmall : ∀ᶠ n:ℕ in atTop, B*ell (anchor α n)≤1/2 := by
    have H := (ell_tendsto α).const_mul B
    have H0 : Tendsto (fun n:ℕ=>B*ell (anchor α n)) atTop (𝓝 0) := by simpa using H
    exact H0.eventually_le_const (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [HA,(anchor_tendsto α).eventually_ge_atTop 1,Hsmall] with n Hn hN hs
  let N:=anchor α n
  let l:=ell N
  let F:=(positiveGram a α n).det/(positiveGram a α (n+1)).det
  let e:=F-(1+r*l+r^2*l^2/2)
  have hp:0<N:=by dsimp [N];linarith
  have hEll:=ell_bounds N hN
  have hl:0≤l:=(by positivity : 0≤1/(2*N)).trans hEll.1
  have hl1:l≤1:=hEll.2.1.trans (by simpa using one_div_le_one_div_of_le (by norm_num : 0<(1:ℝ)) hN)
  have he0:|e|≤A/N^3:=Hn
  have he:|e|≤8*A*l^3:=by
    refine he0.trans ?_
    have H := pow_le_pow_left₀ (show 0≤1/(2*N) by positivity) hEll.1 3
    have E : A/N^3=8*A*(1/(2*N))^3:=by ring
    rw [E]
    exact mul_le_mul_of_nonneg_left H (by positivity)
  have hl2:l^2≤l:=by nlinarith
  have hl3:l^3≤l:=by
    have H:=mul_le_mul_of_nonneg_left hl2 hl
    nlinarith
  have Hs:|r*l+(r*l)^2/2+e|≤1/2:=by
    calc
      _ ≤ |r*l+(r*l)^2/2|+|e|:=abs_add_le _ _
      _ ≤ |r*l|+|(r*l)^2/2|+|e|:=by gcongr;exact abs_add_le _ _
      _ ≤ |r| *l+r^2*l^2/2+8*A*l^3:=by
        rw [abs_mul,abs_of_nonneg hl,abs_of_nonneg (by positivity:(0:ℝ)≤(r*l)^2/2)]
        rw [mul_pow]
        gcongr
      _ ≤ B*l:=by dsimp [B];nlinarith [mul_le_mul_of_nonneg_left hl2 (sq_nonneg r),mul_le_mul_of_nonneg_left hl3 (show 0≤8*A by positivity)]
      _ ≤ _:=hs
  have H:=schur_log_cancellation r l e (8*A) hl hl1 (by positivity) he Hs
  dsimp only at H
  have E:1+r*l+(r*l)^2/2+e=F:=by dsimp [e];ring
  rw [E] at H
  have hdet1 := positive_det_pos a α ha hα n
  have hdet2 := positive_det_pos a α ha hα (n+1)
  have Hlog : Real.log F=Real.log (positiveGram a α n).det-Real.log (positiveGram a α (n+1)).det:=
    Real.log_div hdet1.ne' hdet2.ne'
  rw [Hlog] at H
  change |Real.log (positiveGram a α (n+1)).det-Real.log (positiveGram a α n).det+r*l|≤C/N^3
  rw [show Real.log (positiveGram a α (n+1)).det-Real.log (positiveGram a α n).det+r*l=
    -(Real.log (positiveGram a α n).det-Real.log (positiveGram a α (n+1)).det-r*l) by ring,abs_neg]
  refine H.trans ?_
  have hcoef:0≤8*A+(r^2/2+8*A)*(B+|r|)/2+2*B^3:=by positivity
  calc
    _ ≤ C*l^3:=by dsimp [C,B];gcongr;linarith
    _ ≤ C*(1/N)^3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hEll.2.1 3) hC.le
    _ = _:=by ring

#print axioms log_step
end HilbertPivotLogStep
