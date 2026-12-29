import HilbertBetaModelSubstitution
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertBetaModelExact
open HilbertBetaModelSubstitution HilbertIncompleteBeta HilbertBetaMoments
set_option maxHeartbeats 1000000

theorem cpow_pos_exp (x : ℝ) (hx : 0<x) (z : ℂ) :
    (x:ℂ)^z=exp ((Real.log x:ℂ)*z) := by
  rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),← ofReal_log hx.le]

theorem model_pointwise (v s : ℂ) (ε y : ℝ) (he : 0<ε) (he1 : ε<1)
    (hy : y∈Ioo (0:ℝ) (1-ε)) :
    jacobian (ε/(1-ε)) y • model v s ε (transform (ε/(1-ε)) y)=
      (1-(ε:ℂ))^(-v)*(ε:ℂ)^(v-s)*betaWeight v (s-v) y := by
  let T := 1-ε
  let q := 1-y
  let r := transform (ε/T) y
  let J := jacobian (ε/T) y
  let P := ε+T*r
  have hT : 0<T := by dsimp [T]; linarith
  have hq : 0<q := by dsimp [q]; linarith [hy.2]
  have hyr : 0<y := hy.1
  have hr : 0<r := by dsimp [r,transform,q]; positivity
  have hJ : 0<J := by dsimp [J,jacobian]; positivity
  have hP : 0<P := by dsimp [P]; positivity
  have Er : r=ε/T*y/q := rfl
  have EJ : J=ε/T/q^2 := rfl
  have EP : P=ε/q := by
    change ε+T*r=ε/q
    rw [Er]
    field_simp [hT.ne',hq.ne']
    dsimp [q]
    ring
  change J • ((r:ℂ)^(v-1)*(P:ℂ)^(-s))=
    (1-(ε:ℂ))^(-v)*(ε:ℂ)^(v-s)*((y:ℂ)^(v-1)*(1-(y:ℂ))^(s-v-1))
  rw [show 1-(ε:ℂ)=(T:ℂ) by dsimp [T];push_cast;ring,
    show 1-(y:ℂ)=(q:ℂ) by dsimp [q];push_cast;ring,
    Complex.real_smul,cpow_pos_exp r hr,cpow_pos_exp P hP,
    cpow_pos_exp T hT,cpow_pos_exp ε he,cpow_pos_exp y hyr,cpow_pos_exp q hq]
  have EJe : (J:ℂ)=exp (Real.log J:ℂ) := by rw [← ofReal_exp,Real.exp_log hJ]
  rw [EJe]
  simp only [← exp_add]
  congr 1
  have Lr : Real.log r=Real.log ε-Real.log T+Real.log y-Real.log q := by
    rw [Er,Real.log_div (by positivity : ε/T*y≠0) hq.ne',
      Real.log_mul (by positivity : ε/T≠0) hyr.ne',Real.log_div he.ne' hT.ne']
  have LJ : Real.log J=Real.log ε-Real.log T-2*Real.log q := by
    rw [EJ,Real.log_div (by positivity : ε/T≠0) (by positivity : q^2≠0),
      Real.log_div he.ne' hT.ne',Real.log_pow]
    norm_num
  have LP : Real.log P=Real.log ε-Real.log q := by rw [EP,Real.log_div he.ne' hq.ne']
  rw [Lr,LJ,LP]
  push_cast
  ring

theorem model_integral (v s : ℂ) (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (∫ r in Ioo (0:ℝ) 1,model v s ε r)=
      (1-(ε:ℂ))^(-v)*(ε:ℂ)^(v-s)*incBeta v (s-v) (1-ε) := by
  rw [model_change_variable v s ε he he1]
  unfold incBeta
  rw [intervalIntegral.integral_of_le (by linarith : (0:ℝ)≤1-ε),integral_Ioc_eq_integral_Ioo,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  exact model_pointwise v s ε y he he1 hy

#print axioms cpow_pos_exp
#print axioms model_pointwise
#print axioms model_integral
end HilbertBetaModelExact
