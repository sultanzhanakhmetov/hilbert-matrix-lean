import HilbertHalflineVector
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertShiftTaylor
open HilbertHalflineVector HilbertHalflineInput HilbertPivotInput HilbertKernelRegularity
  HilbertKernelCellBounds HilbertTaylorQuadratic HilbertExpInputL1 LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem deriv_mem (a:ℝ) : MemLp (HilbertHalflineInput.ext (deriv (plus a))) 2 volume := by
  obtain ⟨D,hD,HD⟩:=common_plus_bounds a (1/4) (by norm_num) (by norm_num)
  have hc:ContinuousOn (deriv (plus a)) (Ici 0):=(plus_smooth a 2).differentiable_deriv_two.continuous.continuousOn
  exact (ext_weighted _ (1/4) 0 D (by norm_num) (by norm_num) (by norm_num) hD.le hc (fun t ht=>(HD t ht).2.1)).1

noncomputable def derivativeVec (a:ℝ) : H := (deriv_mem a).toLp (HilbertHalflineInput.ext (deriv (plus a)))

theorem derivative_ae (a:ℝ) : ⇑(derivativeVec a)=ᵐ[volume]HilbertHalflineInput.ext (deriv (plus a)) :=
  (deriv_mem a).coeFn_toLp

theorem taylor_shift (a:ℝ) : ∃ C>0,∀ d (hd:0≤d),
    ‖shifted a d hd-shifted a 0 (by norm_num)-d • derivativeVec a‖≤C*d^2 := by
  obtain ⟨D,hD,HD⟩:=common_plus_bounds a (1/4) (by norm_num) (by norm_num)
  let R := (exp_abs_memLp (1/4) (by norm_num)).toLp (fun t=>Real.exp (-(1/4:ℝ)*|t|))
  let C:=1+D*‖R‖
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro d hd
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
      (fun s hs=>(HD s (ht.trans hs.1)).2.2.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (by linarith [hs.1])) hD.le))
    have E : u t=plus a (t+d)-(plus a t+deriv (plus a) t*(t+d-t)) := by dsimp [u];ring
    rw [E]
    exact H.trans_eq (by ring)
  have H := vector_bound (1/4) (D*d^2) (by norm_num) (by positivity) u x HX Hu
  refine H.trans ?_
  change D*d^2*‖R‖≤C*d^2
  dsimp [C]
  nlinarith [sq_nonneg d]

#print axioms derivative_ae
#print axioms taylor_shift
end HilbertShiftTaylor
