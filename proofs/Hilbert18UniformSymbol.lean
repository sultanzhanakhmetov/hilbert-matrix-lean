import HilbertCriticalSymbol
import HilbertReciprocalCoercivity
open Filter Set
open scoped Topology
namespace Hilbert18UniformSymbol
open PositiveHilbertFactor ReferenceSymbolAnalytic HilbertReciprocalCoercivity
set_option maxHeartbeats 1000000

theorem hX_joint_continuous : Continuous (fun p : ℝ × ℝ => hX p.1 p.2) := by
  unfold hX
  exact ((((continuous_const.mul ((continuous_snd.pow 2).add continuous_const)).mul
    (sd_continuous.comp (continuous_snd.add continuous_fst))).mul
    (sd_continuous.comp (continuous_snd.sub continuous_fst))).div
    (Real.continuous_cosh.comp (continuous_const.mul continuous_snd))
    (fun p => (Real.cosh_pos _).ne'))

theorem hX_uniform_tail (A : ℝ) (hA : 0≤A) :
    ∃ M≥A+1, ∀ a∈Icc 0 A, ∀ x≥M,
      (1/2:ℝ)≤hX a x ∧ hX a x≤1+(A^2+1/4) := by
  have hExp : Tendsto (fun x:ℝ=>Real.exp (Real.pi*x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  have hcos : Tendsto (fun x:ℝ=>Real.cosh (Real.pi*x)) atTop atTop := by
    apply tendsto_atTop_mono (fun x=>?_) (hExp.const_mul_atTop (by norm_num : (0:ℝ)<1/2))
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-(Real.pi*x))]
  obtain ⟨M0,H0⟩ := eventually_atTop.1 (hcos.eventually_ge_atTop (2*Real.cosh (Real.pi*A)))
  let M:=max M0 (A+1)
  refine ⟨M,le_max_right _ _,?_⟩
  intro a ha x hx
  have hax : A+1≤x := (le_max_right M0 (A+1)).trans hx
  have hx0:0≤x := by linarith
  have Hden : 1≤x^2-a^2 := by
    have H := mul_le_mul (show (1:ℝ)≤x-a by linarith [ha.2]) (show (1:ℝ)≤x+a by linarith [ha.1]) zero_le_one (by linarith [ha.2])
    nlinarith only [H]
  have hden : 0<x^2-a^2 := by linarith
  have hnum : 0<x^2+1/4 := by positivity
  have hca : Real.cosh (Real.pi*a)≤Real.cosh (Real.pi*A) := by
    rw [Real.cosh_le_cosh,abs_of_nonneg (mul_nonneg Real.pi_pos.le ha.1),abs_of_nonneg (mul_nonneg Real.pi_pos.le hA)]
    exact mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le
  have hc : 2*Real.cosh (Real.pi*A)≤Real.cosh (Real.pi*x) := H0 _ ((le_max_left _ _).trans hx)
  let q:=Real.cosh (Real.pi*a)/Real.cosh (Real.pi*x)
  have hq0 : 0≤q := by dsimp [q]; positivity
  have hq1 : q≤1/2 := by
    dsimp [q]
    exact (div_le_iff₀ (Real.cosh_pos _)).2 (by linarith)
  have hR : hX a x=(1-q)*(1+(a^2+1/4)/(x^2-a^2)) := by
    have H := hX_identity a x
    change hX a x*(x^2-a^2)/(x^2+1/4)=1-q at H
    field_simp [hden.ne',hnum.ne'] at H ⊢
    nlinarith only [H]
  have hA2 : a^2≤A^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (add_nonneg ha.1 hA)]
  have hR0 : 1≤1+(a^2+1/4)/(x^2-a^2) := by linarith [div_nonneg (show 0≤a^2+1/4 by positivity) hden.le]
  have hR1 : 1+(a^2+1/4)/(x^2-a^2)≤1+(A^2+1/4) := by
    apply add_le_add_left
    apply (div_le_iff₀ hden).2
    nlinarith [mul_nonneg (show 0≤A^2+1/4 by positivity) (sub_nonneg.mpr Hden)]
  rw [hR]
  constructor
  · have H := mul_le_mul (show (1/2:ℝ)≤1-q by linarith) hR0 zero_le_one (by linarith)
    linarith
  · have H := mul_le_mul (show 1-q≤1 by linarith) hR1 (by positivity) zero_le_one
    linarith

theorem hX_uniform_bounds (A : ℝ) (hA : 0≤A) :
    ∃ l u : ℝ, 0<l ∧ ∀ a∈Icc 0 A, ∀ x≥0, l≤hX a x ∧ hX a x≤u := by
  obtain ⟨M,hM,HT⟩:=hX_uniform_tail A hA
  let S := Icc (0:ℝ) A ×ˢ Icc (0:ℝ) M
  have HS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have HS0 : S.Nonempty := ⟨(0,0),⟨⟨le_rfl,hA⟩,⟨le_rfl,by linarith⟩⟩⟩
  obtain ⟨p,hp,hmin⟩:=HS.exists_isMinOn HS0 hX_joint_continuous.continuousOn
  obtain ⟨q,hq,hmax⟩:=HS.exists_isMaxOn HS0 hX_joint_continuous.continuousOn
  refine ⟨min (hX p.1 p.2) (1/2),max (hX q.1 q.2) (1+(A^2+1/4)),
    lt_min (hX_pos _ _) (by norm_num),?_⟩
  intro a ha x hx
  by_cases h : x≤M
  · have H : (a,x)∈S := ⟨ha,⟨hx,h⟩⟩
    exact ⟨(min_le_left _ _).trans (hmin H),(hmax H).trans (le_max_left _ _)⟩
  · have H:=HT a ha x (le_of_not_ge h)
    exact ⟨(min_le_right _ _).trans H.1,H.2.trans (le_max_right _ _)⟩

theorem hY_uniform_bounds (A : ℝ) (hA : 0≤A) :
    ∃ l u : ℝ, 0<l ∧ ∀ a∈Icc 0 A, ∀ y, l≤hY a y ∧ hY a y≤u := by
  obtain ⟨l,u,hl,H⟩:=hX_uniform_bounds A hA
  exact ⟨l,u,hl,fun a ha y=>H a ha _ (Real.sqrt_nonneg _)⟩

#print axioms hX_joint_continuous
#print axioms hX_uniform_tail
#print axioms hX_uniform_bounds
#print axioms hY_uniform_bounds
end Hilbert18UniformSymbol
