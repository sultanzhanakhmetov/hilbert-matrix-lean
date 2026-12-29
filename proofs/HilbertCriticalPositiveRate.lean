import HilbertCriticalPivotTaylor
import HilbertCriticalPivotRatio
import HilbertPositiveRate
import HilbertCriticalGramPos
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalPositiveRate
open HilbertPivotTaylor HilbertPivotRatio HilbertPivotLogBounds HilbertPivotGeometry HilbertTailFinal HilbertHalflineVector HilbertReciprocalCoercivity HilbertKernelRegularity PositiveDeterminantAsymptotic HilbertPivotSecondOrder HilbertPositivePivot HilbertAnalytic HilbertPivotLogStep HilbertPivotTelescope HilbertAnchorLog HilbertStatement ReferenceLinearTrace HilbertPositiveLogRate HilbertPositiveRate HilbertCriticalPivotTaylor HilbertCriticalPivotRatio HilbertCriticalGramPos HilbertCriticalPositiveLimit HilbertCriticalConstants
set_option maxHeartbeats 1500000
theorem second_order_crit (α : ℝ)  (hα:1/2≤α) :
    let u:=shifted 0 0 (by norm_num)
    let T:=Ring.inverse (Khalf 0 α hα)
    let r:=kernel 0 0-⟪u,T u⟫_ℝ
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |(positiveGram 0 α n).det/(positiveGram 0 α (n+1)).det-
          (1+r*ell N+r^2*(ell N)^2/2)|≤C/N^3 := by
  dsimp only
  let u:=shifted 0 0 (by norm_num)
  let T:=Ring.inverse (Khalf 0 α hα)
  let r:=kernel 0 0-⟪u,T u⟫_ℝ
  obtain ⟨C1,hC1,H1⟩:=actual_ratio_crit α hα
  obtain ⟨C2,hC2,H2⟩:=quadratic_expand_crit α hα
  refine ⟨C1+C2+r^2,by positivity,?_⟩
  filter_upwards [H1,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn hN
  let N:=anchor α n
  let ud:=shifted 0 (d N) (geometry_pivot N hN).1
  let J:=kernel 0 0-⟪ud,T ud⟫_ℝ
  let F:=(positiveGram 0 α n).det/(positiveGram 0 α (n+1)).det
  have hp:0<N:=by dsimp [N];linarith
  have hEll:=ell_bounds N hN
  have hEll0 : 0≤ell N:= (by positivity : 0≤1/(2*N)).trans hEll.1
  have hd2 : d N≤1/N:=hEll.2.2.2.trans hEll.2.1
  have hd1 : d N≤1:=(geometry_pivot N hN).2.1
  have Hquad := H2 (d N) hEll.2.2.1 hd1
  change |J-(r+r^2*d N)|≤C2*(d N)^2 at Hquad
  have Hratio:=Hn hN
  change |F-(1+ell N*J)|≤C1/N^3 at Hratio
  have Hgeo := (geometry_pivot N hN).2.2.2
  have HE : |J-(r+r^2*ell N/2)|≤(C2+r^2)/N^2 := by
    rw [show J-(r+r^2*ell N/2)=J-(r+r^2*d N)+r^2*(d N-ell N/2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have Hquad' : |J-(r+r^2*d N)|≤C2/N^2 :=
      Hquad.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEll.2.2.1 hd2 2) hC2.le).trans_eq (by ring))
    exact (add_le_add Hquad' (mul_le_mul_of_nonneg_left Hgeo (sq_nonneg r))).trans_eq (by ring)
  change |F-(1+r*ell N+r^2*(ell N)^2/2)|≤_
  rw [show F-(1+r*ell N+r^2*(ell N)^2/2)=F-(1+ell N*J)+ell N*(J-(r+r^2*ell N/2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hEll0]
  exact (add_le_add Hratio (mul_le_mul hEll.2.1 HE (abs_nonneg _) (by positivity))).trans_eq (by ring)


theorem log_step_crit (α : ℝ)  (hα:1/2≤α) :
    let u:=shifted 0 0 (by norm_num)
    let T:=Ring.inverse (Khalf 0 α hα)
    let r:=kernel 0 0-⟪u,T u⟫_ℝ
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |Real.log (positiveGram 0 α (n+1)).det-Real.log (positiveGram 0 α n).det+r*ell N|≤C/N^3 := by
  dsimp only
  let u:=shifted 0 0 (by norm_num)
  let T:=Ring.inverse (Khalf 0 α hα)
  let r:=kernel 0 0-⟪u,T u⟫_ℝ
  obtain ⟨A,hA,HA⟩:=second_order_crit α hα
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
  let F:=(positiveGram 0 α n).det/(positiveGram 0 α (n+1)).det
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
  have hdet1 := positiveGram_det_pos_crit α hα n
  have hdet2 := positiveGram_det_pos_crit α hα (n+1)
  have Hlog : Real.log F=Real.log (positiveGram 0 α n).det-Real.log (positiveGram 0 α (n+1)).det:=
    Real.log_div hdet1.ne' hdet2.ne'
  rw [Hlog] at H
  change |Real.log (positiveGram 0 α (n+1)).det-Real.log (positiveGram 0 α n).det+r*l|≤C/N^3
  rw [show Real.log (positiveGram 0 α (n+1)).det-Real.log (positiveGram 0 α n).det+r*l=
    -(Real.log (positiveGram 0 α n).det-Real.log (positiveGram 0 α (n+1)).det-r*l) by ring,abs_neg]
  refine H.trans ?_
  have hcoef:0≤8*A+(r^2/2+8*A)*(B+|r|)/2+2*B^3:=by positivity
  calc
    _ ≤ C*l^3:=by dsimp [C,B];gcongr;linarith
    _ ≤ C*(1/N)^3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hEll.2.1 3) hC.le
    _ = _:=by ring


theorem positive_log_rate_crit (α : ℝ)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
      |Real.log (positiveGram 0 α n).det-v0 0*Real.log (anchor α n)-
        (Lcrit+J 0 (α-1/2))|≤C/(anchor α n)^2 := by
  let u:=shifted 0 0 (by norm_num)
  let T:=Ring.inverse (Khalf 0 α hα)
  let r:=kernel 0 0-⟪u,T u⟫_ℝ
  let f:=fun n:ℕ=>Real.log (positiveGram 0 α n).det
  let g:=fun n:ℕ=>f n+r*Real.log (anchor α n)
  obtain ⟨C,hC,HC⟩:=log_step_crit α hα
  have HG : ∀ᶠ n:ℕ in atTop,|g (n+1)-g n|≤C/(anchor α n)^3 := by
    filter_upwards [HC,(anchor_tendsto α).eventually_gt_atTop 0] with n Hn hN
    have Hlog : Real.log (anchor α (n+1))-Real.log (anchor α n)=ell (anchor α n) := by
      unfold ell
      rw [HilbertPivotColumn.anchor_next,Real.log_div (by positivity) hN.ne']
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
  have H := log_coeff_unique f r (v0 0) L (Lcrit+J 0 (α-1/2)) Hl (positive_logdet_limit_crit α hα)
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [Hrate] with n hn
  change |g n-L|≤_ at hn
  rw [H.2] at hn
  change |f n+r*Real.log (anchor α n)-(Lcrit+J 0 (α-1/2))|≤_ at hn
  rw [H.1,neg_mul,← sub_eq_add_neg] at hn
  exact hn


theorem positive_rate_crit (α : ℝ)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |(positiveGram 0 α n).det/
      (N^(v0 0)*Real.exp (Lcrit+J 0 (α-1/2)))-1|≤C/N^2 := by
  obtain ⟨D,hD,HD⟩:=positive_log_rate_crit α hα
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [HD,(anchor_tendsto α).eventually_ge_atTop (D+1)] with n Hn hN
  let N:=anchor α n
  let K:=Lcrit+J 0 (α-1/2)
  let e:=Real.log (positiveGram 0 α n).det-v0 0*Real.log N-K
  have hp:0<N:=by dsimp [N];linarith
  have Hsmall:|e|≤1 := Hn.trans (by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    dsimp [N] at hp ⊢
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr (show D+1≤anchor α n from hN))])
  have HE : Real.exp e=(positiveGram 0 α n).det/(N^(v0 0)*Real.exp K) := by
    unfold e
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log (positiveGram_det_pos_crit α hα n),Real.rpow_def_of_pos hp]
    rw [mul_comm (Real.log N)]
    ring
  have H := Real.abs_exp_sub_one_le Hsmall
  rw [HE] at H
  exact H.trans ((mul_le_mul_of_nonneg_left Hn (by norm_num:0≤(2:ℝ))).trans_eq (by ring))

#print axioms second_order_crit
#print axioms log_step_crit
#print axioms positive_log_rate_crit
#print axioms positive_rate_crit
end HilbertCriticalPositiveRate
