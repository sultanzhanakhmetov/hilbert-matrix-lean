import HilbertIncompleteBetaAsymptotic
import Mathlib.MeasureTheory.Function.JacobianOneDim

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertBetaModelSubstitution
open HilbertIncompleteBeta HilbertBetaMoments
set_option maxHeartbeats 1000000

noncomputable def transform (δ y : ℝ) := δ*y/(1-y)
noncomputable def jacobian (δ y : ℝ) := δ/(1-y)^2
noncomputable def model (v s : ℂ) (ε r : ℝ) : ℂ :=
  (r:ℂ)^(v-1)*((ε+(1-ε)*r:ℝ):ℂ)^(-s)

theorem transform_deriv (δ y : ℝ) (hy : y<1) :
    HasDerivAt (transform δ) (jacobian δ y) y := by
  have H := (((hasDerivAt_id y).const_mul δ).div ((hasDerivAt_id y).const_sub 1)
    (by linarith : 1-y≠0))
  convert H using 1
  unfold jacobian
  simp
  ring

theorem transform_image (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    transform (ε/(1-ε)) '' Ioo (0:ℝ) (1-ε)=Ioo 0 1 := by
  have hd : 0<1-ε := by linarith
  ext r
  constructor
  · rintro ⟨y,hy,rfl⟩
    have hy1 : 0<1-y := by linarith [hy.2]
    refine ⟨by unfold transform; have H := hy.1; positivity,?_⟩
    unfold transform
    apply (div_lt_one hy1).2
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ hd).2
    nlinarith [hy.2]
  · intro hr
    let y := r/(ε/(1-ε)+r)
    have hden : 0<ε/(1-ε)+r := by have H := hr.1; positivity
    have hy : y∈Ioo (0:ℝ) (1-ε) := by
      refine ⟨by dsimp [y]; have H := hr.1; positivity,?_⟩
      dsimp [y]
      apply (div_lt_iff₀ hden).2
      rw [mul_add,mul_div_cancel₀ _ hd.ne']
      nlinarith [hr.2]
    refine ⟨y,hy,?_⟩
    let δ := ε/(1-ε)
    have hδ : 0<δ := by dsimp [δ]; positivity
    have hden' : 0<δ+r := hden
    have hyEq : y=r/(δ+r) := rfl
    have hy1 : 0<1-y := by linarith [hy.2]
    change transform δ y=r
    unfold transform
    apply (div_eq_iff hy1.ne').2
    rw [hyEq]
    field_simp [hden'.ne']
    <;> ring

theorem transform_inj (δ T : ℝ) (hδ : 0<δ) (hT : T≤1) :
    InjOn (transform δ) (Ioo 0 T) := by
  intro x hx y hy H
  have hx1 : 0<1-x := by linarith [hx.2]
  have hy1 : 0<1-y := by linarith [hy.2]
  unfold transform at H
  have HH := (div_eq_div_iff hx1.ne' hy1.ne').1 H
  have E : δ*(x-y)=0 := by linear_combination HH
  exact sub_eq_zero.mp ((mul_eq_zero.mp E).resolve_left hδ.ne')

theorem model_change_variable (v s : ℂ) (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (∫ r in Ioo (0:ℝ) 1,model v s ε r)=
      ∫ y in Ioo (0:ℝ) (1-ε), (jacobian (ε/(1-ε)) y:ℝ) •
        model v s ε (transform (ε/(1-ε)) y) := by
  have hd : 0<ε/(1-ε) := div_pos he (by linarith)
  have H := integral_image_eq_integral_abs_deriv_smul
    (s:=Ioo (0:ℝ) (1-ε)) (f:=transform (ε/(1-ε))) (f':=jacobian (ε/(1-ε)))
    measurableSet_Ioo (fun y hy => (transform_deriv _ _ (by linarith [hy.2])).hasDerivWithinAt)
    (transform_inj _ _ hd (by linarith)) (model v s ε)
  rw [transform_image ε he he1] at H
  rw [H]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro y hy
  dsimp
  rw [abs_of_pos]
  unfold jacobian
  have H : 0<1-y := by linarith [hy.2]
  positivity

#print axioms transform_deriv
#print axioms transform_image
#print axioms transform_inj
#print axioms model_change_variable
end HilbertBetaModelSubstitution
