import Hilbert18UniformPivotSecond
import Hilbert18UniformTelescope
import HilbertCriticalPositiveRate
import HilbertCriticalPivotTaylor
import HilbertCriticalPivotRatio
import HilbertPositiveRate
import HilbertCriticalGramPos
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformPositiveRate
open HilbertPivotTaylor HilbertPivotRatio HilbertPivotLogBounds HilbertPivotGeometry HilbertTailFinal HilbertHalflineVector HilbertReciprocalCoercivity HilbertKernelRegularity PositiveDeterminantAsymptotic HilbertPivotSecondOrder HilbertPositivePivot HilbertAnalytic HilbertPivotLogStep HilbertPivotTelescope HilbertAnchorLog HilbertStatement ReferenceLinearTrace HilbertPositiveLogRate HilbertPositiveRate HilbertCriticalPivotTaylor HilbertCriticalPivotRatio HilbertCriticalGramPos HilbertCriticalPositiveLimit HilbertCriticalConstants
set_option maxHeartbeats 1500000
open Hilbert18UniformPivotSecond Hilbert18UniformTelescope

noncomputable def logConstant (a α:ℝ) := (if a=0 then Lcrit else Lstar a (Real.cosh (Real.pi*a)))+J a (α-1/2)

theorem positive_det_pos_nonneg (a α : ℝ) (ha:0≤a) (hα:1/2≤α) (n:ℕ) : 0<(positiveGram a α n).det := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact positiveGram_det_pos_crit α hα n
  · exact positive_det_pos a α h hα n

theorem positive_limit_nonneg (a α:ℝ) (ha:0≤a) (hα:1/2≤α) :
    Tendsto (fun n:ℕ=>Real.log (positiveGram a α n).det-v0 a*Real.log (n:ℝ)) atTop (𝓝 (logConstant a α)) := by
  rcases eq_or_lt_of_le ha with rfl|h
  · simpa [logConstant] using positive_logdet_limit_crit α hα
  · simpa only [logConstant,if_neg h.ne'] using positive_logdet_limit a α h hα

theorem log_step_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,
    let N:=anchor α n
    let r:=pivotR a α hα
    |Real.log (positiveGram a α (n+1)).det-Real.log (positiveGram a α n).det+r*ell N|≤C/N^3 := by
  obtain ⟨A,hA,HA⟩:=second_order_uniform Pmax α hmax hα
  obtain ⟨R,hR,HR⟩:=pivotR_bound Pmax α hmax hα
  let B:=R+R^2/2+8*A
  let C:=1+8*A+(R^2/2+8*A)*(B+R)/2+2*B^3
  have hB:0<B:=by dsimp [B];positivity
  have hC:0<C:=by dsimp [C];positivity
  have Hsmall : ∀ᶠ n:ℕ in atTop, B*ell (anchor α n)≤1/2 := by
    have H := (ell_tendsto α).const_mul B
    have H0 : Tendsto (fun n:ℕ=>B*ell (anchor α n)) atTop (𝓝 0) := by simpa using H
    exact H0.eventually_le_const (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [HA,(anchor_tendsto α).eventually_ge_atTop 1,Hsmall] with n Hn hN hs a ha
  dsimp only
  let r:=pivotR a α hα
  have hr:|r|≤R:=HR a ha
  have hr2:r^2≤R^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) hr 2
  let N:=anchor α n
  let l:=ell N
  let F:=(positiveGram a α n).det/(positiveGram a α (n+1)).det
  let e:=F-(1+r*l+r^2*l^2/2)
  have hp:0<N:=by dsimp [N];linarith
  have hEll:=ell_bounds N hN
  have hl:0≤l:=(by positivity : 0≤1/(2*N)).trans hEll.1
  have hl1:l≤1:=hEll.2.1.trans (by simpa using one_div_le_one_div_of_le (by norm_num : 0<(1:ℝ)) hN)
  have he0:|e|≤A/N^3:=Hn a ha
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
      _ ≤ B*l:=by dsimp [B];nlinarith [mul_le_mul_of_nonneg_right hr hl,mul_le_mul_of_nonneg_right hr2 (sq_nonneg l),mul_le_mul_of_nonneg_left hl2 (sq_nonneg R),mul_le_mul_of_nonneg_left hl3 (show 0≤8*A by positivity)]
      _ ≤ _:=hs
  have H:=schur_log_cancellation r l e (8*A) hl hl1 (by positivity) he Hs
  dsimp only at H
  have E:1+r*l+(r*l)^2/2+e=F:=by dsimp [e];ring
  rw [E] at H
  have hdet1 := positive_det_pos_nonneg a α ha.1 hα n
  have hdet2 := positive_det_pos_nonneg a α ha.1 hα (n+1)
  have Hlog : Real.log F=Real.log (positiveGram a α n).det-Real.log (positiveGram a α (n+1)).det:=
    Real.log_div hdet1.ne' hdet2.ne'
  rw [Hlog] at H
  change |Real.log (positiveGram a α (n+1)).det-Real.log (positiveGram a α n).det+r*l|≤C/N^3
  rw [show Real.log (positiveGram a α (n+1)).det-Real.log (positiveGram a α n).det+r*l=
    -(Real.log (positiveGram a α n).det-Real.log (positiveGram a α (n+1)).det-r*l) by ring,abs_neg]
  refine H.trans ?_
  have hcoef:0≤8*A+(r^2/2+8*A)*(B+|r|)/2+2*B^3:=by positivity
  calc
    _ ≤ C*l^3:=by dsimp [C,B];gcongr <;> linarith [hr,hr2]
    _ ≤ C*(1/N)^3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hEll.2.1 3) hC.le
    _ = _:=by ring



theorem positive_log_rate_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,
      |Real.log (positiveGram a α n).det-v0 a*Real.log (anchor α n)-logConstant a α|≤C/(anchor α n)^2 := by
  let f:=fun a:ℝ=>fun n:ℕ=>Real.log (positiveGram a α n).det
  let g:=fun a:ℝ=>fun n:ℕ=>f a n+pivotR a α hα*Real.log (anchor α n)
  obtain ⟨C,hC,HC⟩:=log_step_uniform Pmax α hmax hα
  have HG : ∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,|g a (n+1)-g a n|≤C/(anchor α n)^3 := by
    filter_upwards [HC,(anchor_tendsto α).eventually_gt_atTop 0] with n Hn hN a ha
    have Hlog : Real.log (anchor α (n+1))-Real.log (anchor α n)=ell (anchor α n) := by
      unfold ell;rw [HilbertPivotColumn.anchor_next,Real.log_div (by positivity) hN.ne']
    have E :g a (n+1)-g a n=f a (n+1)-f a n+pivotR a α hα*ell (anchor α n) := by
      dsimp [g];rw [← Hlog];ring
    rw [E]
    exact Hn a ha
  obtain ⟨n0,HL⟩:=telescoping_uniform (Icc 0 Pmax) g α C hC.le HG
  refine ⟨4*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn a ha
  obtain ⟨L,Hlim,Hrate⟩:=HL a ha
  let r:=pivotR a α hα
  have Hl : Tendsto (fun n:ℕ=>f a n+r*Real.log (n:ℝ)) atTop (𝓝 L) := by
    have HZ := (anchor_log_shift α).const_mul r
    have HE := Hlim.sub HZ
    have H : Tendsto (fun n:ℕ=>g a n-r*(Real.log (anchor α n)-Real.log (n:ℝ))) atTop (𝓝 L) := by simpa using HE
    apply H.congr;intro k;dsimp [g,r];ring
  have H := log_coeff_unique (f a) r (v0 a) L (logConstant a α) Hl (positive_limit_nonneg a α ha.1 hα)
  have Hn:=Hrate n hn
  change |g a n-L|≤_ at Hn
  rw [H.2] at Hn
  change |f a n+r*Real.log (anchor α n)-logConstant a α|≤_ at Hn
  rw [H.1,neg_mul,← sub_eq_add_neg] at Hn
  exact Hn

theorem positive_rate_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,
    let N:=anchor α n
    |(positiveGram a α n).det/(N^(v0 a)*Real.exp (logConstant a α))-1|≤C/N^2 := by
  obtain ⟨D,hD,HD⟩:=positive_log_rate_uniform Pmax α hmax hα
  refine ⟨2*D,by positivity,?_⟩
  filter_upwards [HD,(anchor_tendsto α).eventually_ge_atTop (D+1)] with n Hn hN a ha
  let N:=anchor α n
  let K:=logConstant a α
  let e:=Real.log (positiveGram a α n).det-v0 a*Real.log N-K
  have hp:0<N:=by dsimp [N];linarith
  have Hsmall:|e|≤1 := (Hn a ha).trans (by
    apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    dsimp [N] at hp ⊢
    nlinarith [mul_nonneg hD.le (sub_nonneg.mpr (show D+1≤anchor α n from hN))])
  have HE : Real.exp e=(positiveGram a α n).det/(N^(v0 a)*Real.exp K) := by
    unfold e
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log (positive_det_pos_nonneg a α ha.1 hα n),Real.rpow_def_of_pos hp]
    rw [mul_comm (Real.log N)];ring
  have H := Real.abs_exp_sub_one_le Hsmall
  rw [HE] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (Hn a ha) (by norm_num:0≤(2:ℝ))).trans_eq (by ring))


#print axioms positive_det_pos_nonneg
#print axioms positive_limit_nonneg
#print axioms log_step_uniform
#print axioms positive_log_rate_uniform
#print axioms positive_rate_uniform
end Hilbert18UniformPositiveRate
