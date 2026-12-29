import HilbertReflectedGammaBound
import Mathlib.Analysis.Complex.CauchyIntegral
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertReflectedGammaRegular
open HilbertReflectedGammaBound HilbertGammaRatioPolynomial
set_option maxHeartbeats 1000000

noncomputable def bpart (b : ℝ) (z : ℂ) : ℂ :=
  if b=0 then -(Gamma (1-I*z)*(Gamma (1+I*z))⁻¹)
  else Gamma ((b:ℂ)-I*z)*(Gamma ((b:ℂ)+I*z))⁻¹

noncomputable def regular (b : ℝ) (z : ℂ) : ℂ :=
  (-1/4:ℂ)*Gamma (3+2*I*z)*(Gamma (1-2*I*z))⁻¹*
  Gamma (1/2-I*z)^2*((Gamma (3/2+I*z))⁻¹)^2*bpart b z

theorem gamma_pos_analytic (w : ℂ) (hw : 0<w.re) : AnalyticAt ℂ Gamma w := by
  apply DifferentiableOn.analyticAt (s:={z:ℂ | 0<z.re}) _ ((isOpen_lt continuous_const continuous_re).mem_nhds hw)
  intro z hz
  exact (differentiableAt_Gamma z (fun n H=>by have HH := congrArg Complex.re H; simp at HH; have hz' : 0<z.re := hz; linarith [Nat.cast_nonneg (α:=ℝ) n])).differentiableWithinAt

theorem inv_gamma_analytic (w : ℂ) : AnalyticAt ℂ (fun z : ℂ=>(Gamma z)⁻¹) w :=
  differentiable_one_div_Gamma.analyticAt w

theorem bpart_analytic (b : ℝ) (z : ℂ) (hb : 0≤b) (hz : -1<z.im) (hbz : b=0 ∨ 0<b+z.im) :
    AnalyticAt ℂ (bpart b) z := by
  by_cases h : b=0
  · subst b
    have H1 : 0<(1-I*z).re := by simp [sub_re,mul_re];linarith
    unfold bpart
    simp only [if_pos rfl]
    exact (((gamma_pos_analytic _ H1).comp (f:=fun w : ℂ=>1-I*w) (x:=z) (by fun_prop)).mul
      ((inv_gamma_analytic _).comp (f:=fun w : ℂ=>1+I*w) (x:=z) (by fun_prop))).neg
  · have h' : 0<b+z.im := hbz.resolve_left h
    have H1 : 0<((b:ℂ)-I*z).re := by simp [sub_re,mul_re];linarith
    unfold bpart
    simp only [if_neg h]
    exact ((gamma_pos_analytic _ H1).comp (f:=fun w : ℂ=>(b:ℂ)-I*w) (x:=z) (by fun_prop)).mul
      ((inv_gamma_analytic _).comp (f:=fun w : ℂ=>(b:ℂ)+I*w) (x:=z) (by fun_prop))

theorem regular_analytic (b : ℝ) (z : ℂ) (hb : 0≤b)
    (hz0 : -1/2<z.im) (hz1 : z.im<3/2) (hbz : b=0 ∨ 0<b+z.im) :
    AnalyticAt ℂ (regular b) z := by
  have H1 : 0<(3+2*I*z).re := by simp [add_re,mul_re];linarith
  have H2 : 0<(1/2-I*z).re := by simp [sub_re,mul_re];linarith
  have A1 : AnalyticAt ℂ (fun w : ℂ=>Gamma (3+2*I*w)) z :=
    (gamma_pos_analytic _ H1).comp (f:=fun w : ℂ=>3+2*I*w) (x:=z) (by fun_prop)
  have A2 : AnalyticAt ℂ (fun w : ℂ=>(Gamma (1-2*I*w))⁻¹) z :=
    (inv_gamma_analytic _).comp (f:=fun w : ℂ=>1-2*I*w) (x:=z) (by fun_prop)
  have A3 : AnalyticAt ℂ (fun w : ℂ=>Gamma (1/2-I*w)) z :=
    (gamma_pos_analytic _ H2).comp (f:=fun w : ℂ=>1/2-I*w) (x:=z) (by fun_prop)
  have A4 : AnalyticAt ℂ (fun w : ℂ=>(Gamma (3/2+I*w))⁻¹) z :=
    (inv_gamma_analytic _).comp (f:=fun w : ℂ=>3/2+I*w) (x:=z) (by fun_prop)
  unfold regular
  exact ((((analyticAt_const.mul A1).mul A2).mul (A3.pow 2)).mul (A4.pow 2)).mul
    (bpart_analytic b z hb (by linarith) hbz)

theorem bpart_eq (b : ℝ) (z : ℂ) (hz : z.re≠0) :
    bpart b z=term b (-1) z := by
  by_cases h : b=0
  · subst b
    unfold bpart term
    rw [if_pos rfl]
    have H1 : I*z≠0 := mul_ne_zero I_ne_zero (by intro H;apply hz;rw [H];rfl)
    have H2 : -(I*z)≠0 := neg_ne_zero.mpr H1
    have H3 := Gamma_add_one (-(I*z)) H2
    have H4 := Gamma_add_one (I*z) H1
    rw [show -(I*z)+1=1-I*z by ring] at H3
    rw [show I*z+1=1+I*z by ring] at H4
    simp only [ofReal_zero,ofReal_neg,ofReal_one,zero_add,neg_mul,one_mul,zero_sub,sub_neg_eq_add] 
    rw [H3,H4]
    have HG : Gamma (I*z)≠0 := Gamma_ne_zero_im _ (by simp [mul_im,hz])
    field_simp [H1,HG,show z≠0 by intro H;apply hz;rw [H];rfl]
    <;> ring
  · unfold bpart term
    rw [if_neg h]
    push_cast
    rw [div_eq_mul_inv]
    congr 3 <;> ring

theorem regular_eq (b : ℝ) (z : ℂ) (hz : z.re≠0) :
    quotient b z*(2+2*I*z)=(1+2*I*z)*regular b z := by
  let w := 2*I*z
  have hw : w.im≠0 := by dsimp [w];simp [mul_im,hz]
  have h0 : w≠0 := by intro H;apply hw;rw [H];simp
  have h1 : w+1≠0 := by intro H;apply hw;have E := congrArg Complex.im H;simpa using E
  have h2 : w+2≠0 := by intro H;apply hw;have E := congrArg Complex.im H;simpa using E
  have H1 := Gamma_add_one w h0
  have H2 := Gamma_add_one (w+1) h1
  have H3 := Gamma_add_one (w+2) h2
  rw [show w+2+1=3+w by ring] at H3
  rw [show w+1+1=w+2 by ring,H1] at H2
  rw [H2] at H3
  have H4 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-w)
  have H5 := one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1/2+I*z)
  have HE : 1/2+I*z=(1+w)/2 := by dsimp [w];ring
  have E1 : -w+1=1-w := by ring
  have E2 : 1/2+I*z+1=3/2+I*z := by ring
  rw [E1] at H4
  rw [E2] at H5
  unfold quotient
  rw [← bpart_eq b z hz]
  unfold term regular
  push_cast
  have Q1 : (0:ℂ)+2*I*z=w := by dsimp [w];ring
  have Q2 : (0:ℂ)-2*I*z=-w := by dsimp [w];ring
  rw [Q1,Q2]
  have C1 : ((1/2:ℂ))+(-1)*I*z=1/2-I*z := by ring
  have C2 : ((1/2:ℂ))-(-1)*I*z=1/2+I*z := by ring
  rw [C1,C2]
  simp only [div_eq_mul_inv] at H5 HE ⊢
  rw [H4,H5,HE,show 2+2*I*z=w+2 by dsimp [w];ring]
  change _=(1+w)*((-1/4:ℂ)*Gamma (3+w)*(Gamma (1-w))⁻¹*
    Gamma (1/2-I*z)^2*((Gamma (3/2+I*z))⁻¹)^2*bpart b z)
  rw [H3]
  ring

theorem regular_half_zero (b : ℝ) :
    (1+2*I*(I/2)) * regular b (I/2)=0 := by
  rw [show (1:ℂ)+2*I*(I/2)=0 by rw [show 2*I*(I/2)=I^2 by ring,I_sq];norm_num,zero_mul]

#print axioms regular_analytic
#print axioms bpart_eq
#print axioms regular_eq
#print axioms regular_half_zero
end HilbertReflectedGammaRegular
