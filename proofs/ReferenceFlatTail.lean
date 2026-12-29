import ReferenceSymbolAnalytic
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Filter Set
open scoped Topology Polynomial
namespace ReferenceFlatTail
open ReferenceSymbolAnalytic
set_option maxHeartbeats 1000000

noncomputable def z (u : ℝ) : ℝ := Real.sqrt (yOf u)

theorem z_pos (u : ℝ) (hu : 0<u) (hu1 : u<1) : 0<z u := by
  unfold z yOf
  apply Real.sqrt_pos_of_pos
  rw [sub_pos,← one_div,lt_div_iff₀ hu]
  linarith

theorem z_sq (u : ℝ) (hu : 0<u) (hu1 : u<1) : z u^2=u⁻¹-1/4 := by
  exact Real.sq_sqrt (yOf_nonneg u hu (by linarith))

theorem z_tendsto : Tendsto z (𝓝[>] (0:ℝ)) atTop := by
  have H : Tendsto yOf (𝓝[>] (0:ℝ)) atTop := by
    unfold yOf
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right (𝓝[>] (0:ℝ)) (-(1/4:ℝ)) (tendsto_inv_nhdsGT_zero (𝕜:=ℝ))
  apply tendsto_atTop.2
  intro M
  filter_upwards [(tendsto_atTop.1 H) (M^2)] with u hu
  have H1 : 0≤yOf u := (sq_nonneg M).trans hu
  have H2 := Real.sq_sqrt H1
  have H3 := Real.sqrt_nonneg (yOf u)
  unfold z
  nlinarith

noncomputable def T (p : ℝ[X]) (m : ℕ) (u : ℝ) : ℝ :=
  if u≤0 then 0 else p.eval (z u)/(z u)^m*Real.exp (-Real.pi*z u)

theorem T_zero (p : ℝ[X]) (m : ℕ) : T p m 0=0 := by simp [T]

theorem polynomial_exp_limit (p : ℝ[X]) :
    Tendsto (fun x : ℝ => p.eval x*Real.exp (-Real.pi*x)) atTop (𝓝 0) := by
  let q := p.comp (Polynomial.C Real.pi⁻¹*Polynomial.X)
  have H := q.tendsto_div_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos)
  apply H.congr
  intro x
  simp only [Function.comp_apply,id_eq,q,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,Real.exp_neg]
  rw [← mul_assoc,inv_mul_cancel₀ Real.pi_pos.ne',one_mul,div_eq_mul_inv,show -Real.pi*x=-(Real.pi*x) by ring,Real.exp_neg]

theorem T_right (p : ℝ[X]) (m : ℕ) : Tendsto (T p m) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have H1 := (polynomial_exp_limit p).comp z_tendsto
  have H2 := (tendsto_inv_atTop_zero.comp z_tendsto).pow m
  have H := H1.mul H2
  simp only [zero_mul] at H
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0<u := hu
  unfold T
  rw [if_neg (not_le_of_gt hu'),div_eq_mul_inv]
  simp only [Function.comp_apply,inv_pow]
  ring

noncomputable def next (p : ℝ[X]) (m : ℕ) : ℝ[X] :=
  -(Polynomial.X^2+Polynomial.C (1/4:ℝ))^2*Polynomial.C (1/2:ℝ)*
    (Polynomial.X*p.derivative-Polynomial.C (m:ℝ)*p-Polynomial.C Real.pi*Polynomial.X*p)

theorem z_deriv (u : ℝ) (hu : 0<u) (hu1 : u<1) :
    HasDerivAt z (-((z u)^2+1/4)^2/(2*z u)) u := by
  have Hu := (hasDerivAt_id u).inv hu.ne'
  have Hy : HasDerivAt yOf (-(u^2)⁻¹) u := by
    unfold yOf
    convert Hu.sub_const (1/4:ℝ) using 1 <;> simp [id] <;> ring
  have H := (Real.hasDerivAt_sqrt (show yOf u≠0 by
    have H := z_pos u hu hu1
    intro He
    simp [z,He] at H)).comp u Hy
  convert H using 1
  unfold z
  have Hsq := z_sq u hu hu1
  change Real.sqrt (yOf u)^2 = _ at Hsq
  rw [Hsq,sub_add_cancel]
  ring

theorem T_deriv_pos (p : ℝ[X]) (m : ℕ) (u : ℝ) (hu : 0<u) (hu1 : u<1) :
    HasDerivAt (T p m) (T (next p m) (m+2) u) u := by
  let v := z u
  have hv : 0<v := z_pos u hu hu1
  let w := -((z u)^2+1/4)^2/(2*z u)
  have H := z_deriv u hu hu1
  have Hp := (p.hasDerivAt v).comp u H
  have Hq := H.pow m
  have Hr := (Real.hasDerivAt_exp (-Real.pi*v)).comp u (H.const_mul (-Real.pi))
  have Hd := (Hp.div Hq (pow_ne_zero _ hv.ne')).mul Hr
  rw [T,if_neg (not_le_of_gt hu)]
  have Hfinal : HasDerivAt (fun u => p.eval (z u)/(z u)^m*Real.exp (-Real.pi*z u))
    ((next p m).eval (z u)/(z u)^(m+2)*Real.exp (-Real.pi*z u)) u := by
    convert Hd using 1
    unfold next
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_neg,Polynomial.eval_sub,Function.comp_apply]
    change -(v^2+1/4)^2*(1/2)*(v*p.derivative.eval v-(m:ℝ)*p.eval v-Real.pi*v*p.eval v)/v^(m+2)*
      Real.exp (-Real.pi*v)=_
    cases m with
    | zero => simp [w,v]; field_simp [show z u≠0 from hv.ne']; ring
    | succ m =>
      push_cast
      simp only [Nat.succ_sub_one,pow_succ]
      dsimp only [v,Pi.mul_apply,Pi.pow_apply,Pi.div_apply,Function.comp_apply]
      field_simp [show z u≠0 from hv.ne']
      <;> ring
  apply Hfinal.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hu] with t ht
  rw [T,if_neg (not_le_of_gt (show 0<t from ht))]

theorem T_deriv_zero (p : ℝ[X]) (m : ℕ) : HasDerivAt (T p m) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : u<0 := hu
    simp [slope,T,hu'.le]
  · have H := T_right (p*(Polynomial.X^2+Polynomial.C (1/4:ℝ))) m
    apply H.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u hu hu1
    have hu' : 0<u := hu
    have hu1' : u<1 := hu1
    rw [slope_def_field,T_zero,T,if_neg (not_le_of_gt hu'),T,if_neg (not_le_of_gt hu')]
    simp only [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C,sub_zero]
    rw [z_sq u hu' hu1',sub_add_cancel]
    ring

theorem T_deriv (p : ℝ[X]) (m : ℕ) (u : ℝ) (hu : u<1) :
    HasDerivAt (T p m) (T (next p m) (m+2) u) u := by
  rcases lt_trichotomy u 0 with h | h | h
  · rw [T,if_pos h.le]
    apply (hasDerivAt_const u (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with x hx
    rw [T,if_pos (le_of_lt (show x<0 from hx))]
  · subst u
    rw [T_zero]
    exact T_deriv_zero p m
  · exact T_deriv_pos p m u h hu

theorem T_smooth (k : ℕ) (p : ℝ[X]) (m : ℕ) : ContDiffOn ℝ k (T p m) (Iio 1) := by
  induction k generalizing p m with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun u hu => (T_deriv p m u hu).continuousAt.continuousWithinAt
  | succ k ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio]
    refine ⟨fun u hu => (T_deriv p m u hu).differentiableAt.differentiableWithinAt,by simp,?_⟩
    apply (ih (next p m) (m+2)).congr
    intro u hu
    exact (T_deriv p m u hu).deriv

noncomputable def E : ℝ→ℝ := T 1 0

theorem E_smooth : ContDiffOn ℝ 3 E (Iio 1) := T_smooth 3 1 0

theorem E_eq (u : ℝ) (hu : 0<u) : E u=Real.exp (-Real.pi*z u) := by simp [E,T,not_le_of_gt hu]

theorem E_zero : E 0=0 := T_zero _ _

#print axioms polynomial_exp_limit
#print axioms T_right
#print axioms T_deriv
#print axioms E_smooth
end ReferenceFlatTail
