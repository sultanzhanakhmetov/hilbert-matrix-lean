import HilbertPivotR
import HilbertHalflineSymmetric
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotTaylor
open HilbertHalflineVector HilbertShiftTaylor HilbertHalflineSymmetric HilbertPivotR
  HilbertReciprocalCoercivity CoerciveCompression HilbertKernelRegularity LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem quadratic_expand (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ d (hd:0≤d),d≤1 →
    let u:=shifted a 0 (by norm_num)
    let T:=Ring.inverse (Khalf a α hα)
    let r:=kernel a 0-⟪u,T u⟫_ℝ
    let ud:=shifted a d hd
    |kernel a 0-⟪ud,T ud⟫_ℝ-(r+r^2*d)|≤C*d^2 := by
  obtain ⟨A,hA,HA⟩:=taylor_shift a
  obtain ⟨c,hc,_,_,Hhalf⟩:=common_coercivity a α ha hα
  let u:=shifted a 0 (by norm_num)
  let T:=Ring.inverse (Khalf a α hα)
  let v:=derivativeVec a
  let r:=kernel a 0-⟪u,T u⟫_ℝ
  let M:=c⁻¹
  let B:=‖v‖+A
  let C:=1+2*A*M*‖u‖+M*B^2
  have hM:0≤M:=by dsimp [M];positivity
  have hB:0≤B:=by dsimp [B];positivity
  have HT:‖T‖≤M:=inverse_bound _ c hc Hhalf
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro d hd hd1
  dsimp only
  let ud:=shifted a d hd
  let h:=ud-u
  let e:=h-d • v
  have HE:‖e‖≤A*d^2:=HA d hd
  have Hh : h=d • v+e := by dsimp [e];abel
  have HhN:‖h‖≤B*d := by
    rw [Hh]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hd]
    have hd2 : d^2≤d:=by nlinarith
    exact (add_le_add_left HE _).trans (by dsimp [B];nlinarith [mul_le_mul_of_nonneg_left hd2 hA.le])
  have Htu:‖T u‖≤M*‖u‖:=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right HT (norm_nonneg _))
  have Hth:‖T h‖≤M*(B*d):=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul HT HhN (norm_nonneg _) hM)
  have Hinner (x y:H):|⟪x,y⟫_ℝ|≤‖x‖*‖y‖:=by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) x y
  have H1:|⟪e,T u⟫_ℝ|≤A*d^2*(M*‖u‖):=(Hinner _ _).trans (mul_le_mul HE Htu (norm_nonneg _) (by positivity))
  have H2:|⟪h,T h⟫_ℝ|≤(B*d)*(M*(B*d)):=(Hinner _ _).trans (mul_le_mul HhN Hth (norm_nonneg _) (by positivity))
  have Hsym : ⟪u,T h⟫_ℝ=⟪h,T u⟫_ℝ:=by rw [inverse_symmetric a α ha hα,real_inner_comm]
  have Hr : ⟪v,T u⟫_ℝ= -r^2/2:=actual_r a α ha hα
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

#print axioms quadratic_expand
end HilbertPivotTaylor
