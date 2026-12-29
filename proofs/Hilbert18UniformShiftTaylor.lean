import Hilbert18UniformForwardInverse
import HilbertCriticalPivotTaylor
import HilbertHalflineVector
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformShiftTaylor
open HilbertHalflineVector HilbertHalflineInput HilbertPivotInput HilbertKernelRegularity
  HilbertKernelCellBounds HilbertTaylorQuadratic HilbertExpInputL1 LogEmbeddingHilbert
set_option maxHeartbeats 1500000

open HilbertReciprocalCoercivity HilbertHalflineSymmetric Hilbert18UniformForwardInverse HilbertShiftTaylor Hilbert18UniformCoercivity HilbertCriticalPivotTaylor HilbertPivotTaylor HilbertPivotR HilbertCriticalPivotR CoerciveCompression
theorem taylor_shift_uniform (Pmax:ℝ) (hmax:0≤Pmax) : ∃ C>0,∀ a∈Icc 0 Pmax,∀ d (hd:0≤d),
    ‖shifted a d hd-shifted a 0 (by norm_num)-d • derivativeVec a‖≤C*d^2 := by
  obtain ⟨D,hD,HD⟩:=common_plus_bounds_uniform Pmax (1/4) hmax (by norm_num) (by norm_num)
  let R := (exp_abs_memLp (1/4) (by norm_num)).toLp (fun t=>Real.exp (-(1/4:ℝ)*|t|))
  let C:=1+D*‖R‖
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro a ha d hd
  let u:=fun t:ℝ=>plus a (t+d)-plus a t-d*deriv (plus a) t
  let x:=shifted a d hd-shifted a 0 (by norm_num)-d • derivativeVec a
  have HX : ⇑x=ᵐ[volume]HilbertHalflineInput.ext u := by
    filter_upwards [Lp.coeFn_sub (shifted a d hd-shifted a 0 (by norm_num)) (d • derivativeVec a),
      Lp.coeFn_sub (shifted a d hd) (shifted a 0 (by norm_num)),Lp.coeFn_smul d (derivativeVec a),
      shifted_ae a d hd,shifted_ae a 0 (by norm_num),derivative_ae a] with t H1 H2 H3 H4 H5 H6
    change (shifted a d hd-shifted a 0 (by norm_num)-d • derivativeVec a : H) t=HilbertHalflineInput.ext u t
    rw [H1,Pi.sub_apply,H2,Pi.sub_apply,H3,Pi.smul_apply,smul_eq_mul,H4,H5,H6]
    by_cases ht:t∈Ici (0:ℝ)
    · simp [HilbertHalflineInput.ext,Set.indicator_of_mem ht,u]
    · simp [HilbertHalflineInput.ext,Set.indicator_of_notMem ht]
  have Hu (t:ℝ) (ht:0≤t):|u t|≤D*d^2*Real.exp (-(1/4:ℝ)*t) := by
    have Hf (s:ℝ) : HasDerivAt (plus a) (deriv (plus a) s) s :=
      ((plus_smooth a 2).differentiable (by norm_num) s).hasDerivAt
    have Hf1 (s:ℝ) : HasDerivAt (deriv (plus a)) (deriv (deriv (plus a)) s) s :=
      ((plus_smooth a 2).differentiable_deriv_two s).hasDerivAt
    have H := taylor_bound (plus a) (deriv (plus a)) (deriv (deriv (plus a))) t (t+d) t (t+d)
      (D*Real.exp (-(1/4:ℝ)*t)) ⟨le_rfl,by linarith⟩ ⟨by linarith,le_rfl⟩ (by positivity)
      (fun s _=>(Hf s).hasDerivWithinAt) (fun s _=>(Hf1 s).hasDerivWithinAt)
      (fun s hs=>(HD a ha s (ht.trans hs.1)).2.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [hs.1])) hD.le))
    have E : u t=plus a (t+d)-(plus a t+deriv (plus a) t*(t+d-t)) := by dsimp [u];ring
    rw [E]
    exact H.trans_eq (by ring)
  have H := vector_bound (1/4) (D*d^2) (by norm_num) (by positivity) u x HX Hu
  refine H.trans ?_
  change D*d^2*‖R‖≤C*d^2
  dsimp [C]
  nlinarith [sq_nonneg d]


theorem vector_norm_uniform (Pmax:ℝ) (hmax:0≤Pmax) :
    ∃ C>0,∀ a∈Icc 0 Pmax, (∀ d (hd:0≤d),‖shifted a d hd‖≤C) ∧ ‖derivativeVec a‖≤C := by
  obtain ⟨D,hD,HD⟩:=common_plus_bounds_uniform Pmax (1/4) hmax (by norm_num) (by norm_num)
  let C:=1+D*‖(exp_abs_memLp (1/4) (by norm_num)).toLp (fun t=>Real.exp (-(1/4:ℝ)*|t|))‖
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro a ha
  refine ⟨?_,?_⟩
  · intro d hd
    apply (vector_bound (1/4) D (by norm_num) hD.le _ _ (shifted_ae a d hd) (fun t ht=>?_)).trans (by dsimp [C];linarith)
    exact ((HD a ha (t+d) (by linarith)).1).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hD.le)
  · exact (vector_bound (1/4) D (by norm_num) hD.le _ _ (derivative_ae a) (fun t ht=>(HD a ha t ht).2.1)).trans (by dsimp [C];linarith)

theorem actual_r_nonneg (a α:ℝ) (ha:0≤a) (hα:1/2≤α) :
    let u:=shifted a 0 (by norm_num)
    let T:=Ring.inverse (Khalf a α hα)
    let r:=kernel a 0-⟪u,T u⟫_ℝ
    ⟪derivativeVec a,T u⟫_ℝ= -r^2/2 := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact actual_r_crit α hα
  · exact actual_r a α h hα

theorem inverse_symmetric_nonneg (a α:ℝ) (ha:0≤a) (hα:1/2≤α) (x y:H) :
    ⟪x,Ring.inverse (Khalf a α hα) y⟫_ℝ=⟪Ring.inverse (Khalf a α hα) x,y⟫_ℝ := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact inverse_symmetric_crit α hα x y
  · exact inverse_symmetric a α h hα x y

theorem quadratic_expand_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ a∈Icc 0 Pmax,∀ d (hd:0≤d),d≤1 →
    let u:=shifted a 0 (by norm_num)
    let T:=Ring.inverse (Khalf a α hα)
    let r:=kernel a 0-⟪u,T u⟫_ℝ
    let ud:=shifted a d hd
    |kernel a 0-⟪ud,T ud⟫_ℝ-(r+r^2*d)|≤C*d^2 := by
  obtain ⟨A,hA,HA⟩:=taylor_shift_uniform Pmax hmax
  obtain ⟨U,hU,HU⟩:=vector_norm_uniform Pmax hmax
  obtain ⟨c,hc,_,HT⟩:=coercivity_frequency_uniform Pmax α hmax hα
  let M:=c⁻¹
  let B:=U+A
  let C:=1+2*A*M*U+M*B^2
  have hM:0≤M:=by dsimp [M];positivity
  have hB:0≤B:=by dsimp [B];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro a ha d hd hd1
  dsimp only
  let u:=shifted a 0 (by norm_num)
  let T:=Ring.inverse (Khalf a α hα)
  let v:=derivativeVec a
  let r:=kernel a 0-⟪u,T u⟫_ℝ
  have HT':‖T‖≤M:=inverse_bound _ c hc (HT a ha).2
  have Hu:‖u‖≤U:=(HU a ha).1 0 (by norm_num)
  have Hv:‖v‖≤U:=(HU a ha).2
  let ud:=shifted a d hd
  let h:=ud-u
  let e:=h-d • v
  have HE:‖e‖≤A*d^2:=HA a ha d hd
  have Hh : h=d • v+e := by dsimp [e];abel
  have HhN:‖h‖≤B*d := by
    rw [Hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    have hd2 : d^2≤d:=by nlinarith
    exact (add_le_add_left HE _).trans (by dsimp [B];nlinarith [mul_le_mul_of_nonneg_left hd2 hA.le,mul_le_mul_of_nonneg_right Hv hd])
  have Htu:‖T u‖≤M*U:=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul HT' Hu (norm_nonneg _) hM)
  have Hth:‖T h‖≤M*(B*d):=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul HT' HhN (norm_nonneg _) hM)
  have Hinner (x y:H):|⟪x,y⟫_ℝ|≤‖x‖*‖y‖:=by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) x y
  have H1:|⟪e,T u⟫_ℝ|≤A*d^2*(M*U):=(Hinner _ _).trans (mul_le_mul HE Htu (norm_nonneg _) (by positivity))
  have H2:|⟪h,T h⟫_ℝ|≤(B*d)*(M*(B*d)):=(Hinner _ _).trans (mul_le_mul HhN Hth (norm_nonneg _) (by positivity))
  have Hsym : ⟪u,T h⟫_ℝ=⟪h,T u⟫_ℝ:=by rw [inverse_symmetric_nonneg a α ha.1 hα,real_inner_comm]
  have Hr : ⟪v,T u⟫_ℝ= -r^2/2:=actual_r_nonneg a α ha.1 hα
  have Hexp : ⟪ud,T ud⟫_ℝ=⟪u,T u⟫_ℝ+2*d*⟪v,T u⟫_ℝ+2*⟪e,T u⟫_ℝ+⟪h,T h⟫_ℝ := by
    have E:ud=u+h:=by dsimp [h];abel
    nth_rw 1 [E]
    rw [E,map_add,inner_add_left,inner_add_right,inner_add_right,Hsym]
    have H3:⟪h,T u⟫_ℝ=d*⟪v,T u⟫_ℝ+⟪e,T u⟫_ℝ:=by rw [Hh,inner_add_left,real_inner_smul_left]
    rw [H3]
    ring
  change |kernel a 0-⟪ud,T ud⟫_ℝ-(r+r^2*d)|≤C*d^2
  rw [Hexp,Hr,show kernel a 0-(⟪u,T u⟫_ℝ+2*d*(-r^2/2)+2*⟪e,T u⟫_ℝ+⟪h,T h⟫_ℝ)-(r+r^2*d)=
    -(2*⟪e,T u⟫_ℝ+⟪h,T h⟫_ℝ) by dsimp [r];ring,abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  exact (add_le_add (mul_le_mul_of_nonneg_left H1 (by norm_num)) H2).trans (by dsimp [C];nlinarith [sq_nonneg d])


#print axioms taylor_shift_uniform
#print axioms vector_norm_uniform
#print axioms actual_r_nonneg
#print axioms inverse_symmetric_nonneg
#print axioms quadratic_expand_uniform
end Hilbert18UniformShiftTaylor
