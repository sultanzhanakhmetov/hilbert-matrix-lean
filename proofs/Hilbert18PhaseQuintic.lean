import Hilbert18PhaseTaylor
import Hilbert18AmplitudeScalarQuad
open Set Filter
namespace Hilbert18PhaseQuintic
open Hilbert18PhaseTaylor Hilbert18PhaseSlope Hilbert18CriticalData Hilbert18Statement Hilbert18AmplitudeScalarQuad
set_option maxHeartbeats 1000000

theorem deriv_even_odd (f:ℝ→ℝ)(hf:Differentiable ℝ f)(he:∀ x,f (-x)=f x)(x:ℝ):
    deriv f (-x)= -deriv f x:=by
  have H:= (hf (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)
  have E:f ∘ (fun y:ℝ=>-y)=f:=funext he
  change HasDerivAt (f ∘ (fun y:ℝ=>-y)) _ x at H
  rw [E] at H
  have HH:=H.deriv
  linarith

theorem deriv_odd_even (f:ℝ→ℝ)(hf:Differentiable ℝ f)(he:∀ x,f (-x)= -f x)(x:ℝ):
    deriv f (-x)=deriv f x:=by
  have H:= (hf (-x)).hasDerivAt.comp x ((hasDerivAt_id x).neg)
  have E:f ∘ (fun y:ℝ=>-y)=fun y=>-f y:=funext he
  change HasDerivAt (f ∘ (fun y:ℝ=>-y)) _ x at H
  rw [E] at H
  have HH:=H.unique (hf x).hasDerivAt.neg
  linarith

theorem phase_quintic (α:ℝ)(ha:1/2≤α):
    ∃ C≥0,∀ a∈Icc (0:ℝ) 1,
      |theta α a-theta α 0-ell α*a-(deriv (deriv (thetaSlope α)) 0)/6*a^3|≤C*a^5:=by
  let f:=thetaSlope α
  have HA(x:ℝ):AnalyticAt ℝ f x:=slope_analytic α x ha
  have Hf:Differentiable ℝ f:=fun x=>(HA x).differentiableAt
  have Hf1:Differentiable ℝ (deriv f):=fun x=>(HA x).deriv.differentiableAt
  have Hf2(x:ℝ):AnalyticAt ℝ (deriv (deriv f)) x:=(HA x).deriv.deriv
  have He(x:ℝ):f (-x)=f x:=slope_even α x ha
  have Ho(x:ℝ):deriv f (-x)= -deriv f x:=deriv_even_odd f Hf He x
  have H2e(x:ℝ):deriv (deriv f) (-x)=deriv (deriv f) x:=deriv_odd_even _ Hf1 Ho x
  obtain ⟨C,hC,HC⟩:=even_analytic_quad (deriv (deriv f)) Hf2 H2e
  let b:=deriv (deriv f) 0
  let g:=fun x:ℝ=>deriv f x-b*x
  have Hg(x:ℝ):HasDerivAt g (deriv (deriv f) x-b) x:=by
    simpa [g,id] using (Hf1 x).hasDerivAt.sub ((hasDerivAt_id x).const_mul b)
  have HG(s:ℝ)(hs:0≤s)(hs1:s≤1):|g s|≤C*s^3:=by
    have H:‖g s-g 0‖≤(C*s^2)*‖s-0‖:=(convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(Hg x).differentiableAt)
      (fun x hx=>by rw [(Hg x).deriv,Real.norm_eq_abs]; exact (HC x ⟨hx.1,hx.2.trans hs1⟩).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 2) hC))
      ⟨by norm_num,hs⟩ ⟨hs,le_rfl⟩
    have E:g 0=0:=by dsimp [g,f];rw [slope_deriv_zero α ha];ring
    rw [E,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs] at H
    exact H.trans_eq (by ring)
  let k:=fun x:ℝ=>f x-f 0-b/2*x^2
  have Hk(x:ℝ):HasDerivAt k (g x) x:=by
    have H:=((hasDerivAt_id x).pow 2).const_mul (b/2)
    convert ((Hf x).hasDerivAt.sub_const (f 0)).sub H using 1 <;> simp [k,g,id] <;> ring
  have HK(s:ℝ)(hs:0≤s)(hs1:s≤1):|k s|≤C*s^4:=by
    have H:‖k s-k 0‖≤(C*s^3)*‖s-0‖:=(convex_Icc (0:ℝ) s).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(Hk x).differentiableAt)
      (fun x hx=>by rw [(Hk x).deriv,Real.norm_eq_abs]; exact (HG x hx.1 (hx.2.trans hs1)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 3) hC))
      ⟨by norm_num,hs⟩ ⟨hs,le_rfl⟩
    have E:k 0=0:=by dsimp [k];ring
    rw [E,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hs] at H
    exact H.trans_eq (by ring)
  let t:=fun x:ℝ=>theta α x-theta α 0-ell α*x-b/6*x^3
  have Ht(x:ℝ):HasDerivAt t (k x) x:=by
    have H1:=((hasDerivAt_id x).pow 3).const_mul (b/6)
    have H2:=((hasDerivAt_id x).const_mul (ell α))
    convert (((theta_deriv α x ha).sub_const (theta α 0)).sub H2).sub H1 using 1
    simp [k,f,slope_zero α ha,id] <;> ring
  refine ⟨C,hC,?_⟩
  intro a ha'
  have H:‖t a-t 0‖≤(C*a^4)*‖a-0‖:=(convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_deriv_le
      (fun x _=>(Ht x).differentiableAt)
      (fun x hx=>by rw [(Ht x).deriv,Real.norm_eq_abs]; exact (HK x hx.1 (hx.2.trans ha'.2)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1 hx.2 4) hC))
      ⟨by norm_num,ha'.1⟩ ⟨ha'.1,le_rfl⟩
  have E:t 0=0:=by dsimp [t];ring
  rw [E,sub_zero,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg ha'.1] at H
  exact H.trans_eq (by ring)

#print axioms deriv_even_odd
#print axioms deriv_odd_even
#print axioms phase_quintic
end Hilbert18PhaseQuintic
