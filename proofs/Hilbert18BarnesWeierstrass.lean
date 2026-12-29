import Hilbert18BarnesReal
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Hilbert18PolygammaBounds
open Complex Set Filter
open scoped Topology
namespace Hilbert18BarnesWeierstrass
set_option maxHeartbeats 900000

-- q is the argument of Barnes G, z=q-1. These are the standard entire product
-- factors in the right half-plane, with the principal log of 1+z/(n+1).
noncomputable def term (n:ℕ)(z:ℂ):ℂ:=
    (n+1:ℂ)*Complex.log (1+z/(n+1))-z+z^2/(2*(n+1))

noncomputable def termD (n:ℕ)(z:ℂ):ℂ:=z^2/((n+1)*(n+1+z))

noncomputable def logG (q:ℂ):ℂ:=
    (q-1)*Complex.log (2*Real.pi)/2-((1+Real.eulerMascheroniConstant)*(q-1)^2+(q-1))/2+
    ∑' n:ℕ,term n (q-1)

theorem term_zero (n:ℕ):term n 0=0:=by simp [term,Complex.log_one]

theorem term_deriv (n:ℕ)(z:ℂ)(hz:-1<z.re):HasDerivAt (term n) (termD n z) z:=by
  let m:ℂ:=(n+1:ℂ)
  have hm:m≠0:=by dsimp [m];exact_mod_cast Nat.succ_ne_zero n
  have hmr:0<(n+1:ℝ):=by positivity
  have Hr:0<(1+z/m).re:=by
    have E:m=((n+1:ℝ):ℂ):=by dsimp [m];push_cast;ring
    rw [E,Complex.add_re,Complex.one_re,Complex.div_ofReal_re]
    have HH: -1<z.re/(n+1:ℝ):=(lt_div_iff₀ hmr).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  have hs:1+z/m∈slitPlane:=mem_slitPlane_iff.mpr (Or.inl Hr)
  have Hnz:(m+z)≠0:=by
    intro H
    have H1:=congrArg Complex.re H
    simp [m] at H1
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  have H:HasDerivAt (fun w:ℂ=>1+w/m) (1/m) z:=by
    simpa using ((hasDerivAt_id z).div_const m).const_add (1:ℂ)
  have HL:HasDerivAt (fun w:ℂ=>Complex.log (1+w/m)) ((1+z/m)⁻¹*(1/m)) z:=by
    simpa [Function.comp_def] using (Complex.hasDerivAt_log hs).comp z H
  have HH:=((HL.const_mul m).sub (hasDerivAt_id z)).add (((hasDerivAt_id z).pow 2).div_const (2*m))
  convert HH using 1
  unfold termD
  simp only [id, Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  change _=m*((1+z/m)⁻¹*(1/m))-1+2*z/(2*m)
  have H1:1+z/m≠0:=by
    intro hh
    rw [hh,Complex.zero_re] at Hr
    exact (lt_irrefl _ Hr)
  change z^2/(m*(m+z))=m*((1+z/m)⁻¹*(1/m))-1+2*z/(2*m)
  have EE:1+z/m=(m+z)/m:=by field_simp [hm]
  rw [EE]
  field_simp [hm,Hnz] <;> ring

theorem termD_bound (n:ℕ)(z:ℂ)(c R:ℝ)(hc:0<c)(hc1:c≤1)
    (hz:c-1<z.re)(hR:‖z‖<R):‖termD n z‖≤(R^2/c)/(1+(n:ℝ))^2:=by
  have hm:0<(1+(n:ℝ)):=by positivity
  have hn:‖(n+1:ℂ)‖=1+(n:ℝ):=by
    rw [show (n+1:ℂ)=((n+1:ℝ):ℂ) by push_cast;ring,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    ring
  have HE:c*(1+(n:ℝ))≤(n+1+z:ℂ).re:=by
    simp only [Complex.add_re,Complex.natCast_re,Complex.one_re]
    nlinarith [mul_le_mul_of_nonneg_right hc1 (Nat.cast_nonneg (α:=ℝ) n)]
  have HL:c*(1+(n:ℝ))≤‖(n+1+z:ℂ)‖:=HE.trans (Complex.re_le_norm _)
  have Hpos:0<‖(n+1+z:ℂ)‖:=(mul_pos hc hm).trans_le HL
  unfold termD
  rw [norm_div,norm_pow,norm_mul,hn]
  have HH:‖z‖^2≤R^2:=pow_le_pow_left₀ (norm_nonneg _) hR.le 2
  refine (div_le_div_of_nonneg_right HH (by positivity)).trans ?_
  have Hd:c*(1+(n:ℝ))^2≤(1+(n:ℝ))*‖(n+1+z:ℂ)‖:=by nlinarith [mul_le_mul_of_nonneg_left HL hm.le]
  exact (div_le_div_of_nonneg_left (sq_nonneg R) (by positivity) Hd).trans_eq (by field_simp [hc.ne',hm.ne'] <;> ring)

theorem sum_deriv (z:ℂ)(hz:-1<z.re):
    HasDerivAt (fun w:ℂ=>∑' n:ℕ,term n w) (∑' n:ℕ,termD n z) z:=by
  let c:=min (1/2:ℝ) ((1+z.re)/2)
  let R:=‖z‖+1
  have hc:0<c:=lt_min (by norm_num) (by linarith)
  have hc1:c≤1:=(min_le_left _ _).trans (by norm_num)
  let S:Set ℂ:={w|c-1<w.re} ∩ Metric.ball 0 R
  have hS:IsOpen S:=(isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hconv:Convex ℝ S:=(convex_halfSpace_re_gt (c-1)).inter (convex_ball 0 R)
  have hzmem:z∈S:=by
    refine ⟨?_,?_⟩
    · change c-1<z.re
      have H:=min_le_right (1/2:ℝ) ((1+z.re)/2)
      dsimp [c] at *
      linarith
    · rw [Metric.mem_ball,dist_zero_right]
      dsimp [R];linarith
  have hzero:(0:ℂ)∈S:=by
    refine ⟨?_,?_⟩
    · change c-1<(0:ℂ).re
      have H:c≤1/2:=min_le_left _ _
      norm_num
      linarith
    · rw [Metric.mem_ball,dist_self]
      dsimp [R];positivity
  have hsum:Summable (fun n:ℕ=>term n 0):=by simp_rw [term_zero];exact summable_zero
  have HD(n:ℕ)(w:ℂ)(hw:w∈S):HasDerivAt (term n) (termD n w) w:=term_deriv n w (by have H: c-1<w.re:=hw.1;linarith)
  have HB(n:ℕ)(w:ℂ)(hw:w∈S):‖termD n w‖≤(R^2/c)/(1+(n:ℝ))^2:=termD_bound n w c R hc hc1 hw.1 (by simpa [Metric.mem_ball] using hw.2)
  exact hasDerivAt_tsum_of_isPreconnected (Hilbert18PolygammaBounds.bound_summable (R^2/c)) hS hconv.isPreconnected HD HB hzero hsum hzmem

theorem logG_analytic (q:ℂ)(hq:0<q.re):AnalyticAt ℂ logG q:=by
  have U:IsOpen {z:ℂ|-1<z.re}:=isOpen_lt continuous_const Complex.continuous_re
  have H:DifferentiableOn ℂ (fun z:ℂ=>∑' n:ℕ,term n z) {z:ℂ|-1<z.re}:=by
    intro z hz;exact (sum_deriv z hz).differentiableAt.differentiableWithinAt
  have Hq:q-1∈{z:ℂ|-1<z.re}:=by simp;linarith
  have HA:=H.analyticOnNhd U _ Hq
  have Hline:AnalyticAt ℂ (fun w:ℂ=>w-1) q:=analyticAt_id.sub analyticAt_const
  have HAt:AnalyticAt ℂ (fun z:ℂ=>∑' n:ℕ,term n z) ((fun w:ℂ=>w-1) q):=HA
  have HC:AnalyticAt ℂ (fun q:ℂ=>∑' n:ℕ,term n (q-1)) q:=HAt.comp (f:=fun w:ℂ=>w-1) Hline
  unfold logG
  exact (((Hline.mul analyticAt_const).div analyticAt_const (by norm_num : (2:ℂ)≠0)).sub ((((analyticAt_const.mul (Hline.pow 2)).add Hline)).div analyticAt_const (by norm_num : (2:ℂ)≠0))).add HC

#print axioms term_zero
#print axioms term_deriv
#print axioms termD_bound
#print axioms sum_deriv
#print axioms logG_analytic
end Hilbert18BarnesWeierstrass
