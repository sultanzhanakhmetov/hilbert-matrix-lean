import Hilbert18BarnesBridge
open Complex Set Filter
open scoped Topology
namespace FullStrip
open Hilbert18BarnesBridge Hilbert18BarnesStrip Hilbert18BarnesComplexCoeff
set_option maxHeartbeats 2000000

/-- d times the integral side of the bridge, regularized also at -1/2. -/
noncomputable def whole (α:ℝ)(d:ℂ):ℂ:=
  Ewide (α-1/2) d*Gamma (α:ℂ)*Gamma (2+2*d)*
     (Gamma (1/2+d))⁻¹^2*(Gamma ((α-1/2:ℝ)+d))⁻¹/4

theorem whole_analytic (α:ℝ)(hα:1/2≤α)(d:ℂ)(hd:-1<d.re)(hd1:d.re<1):AnalyticAt ℂ (whole α) d:=by
  have HE:=Ewide_analytic (α-1/2) (by linarith) d (abs_lt.mpr ⟨by linarith,hd1⟩)
  have hpos:0<(2+2*d).re:=by simp [Complex.mul_re];linarith
  have HG0:DifferentiableOn ℂ Gamma {z:ℂ|0<z.re}:=by
    intro z hz
    exact (Complex.differentiableAt_Gamma z (fun n H=>by
      have HH:=congrArg Complex.re H
      simp at HH
      change 0<z.re at hz
      linarith [show 0≤(n:ℝ) by positivity])).differentiableWithinAt
  have HG1:AnalyticAt ℂ Gamma (2+2*d):=HG0.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hpos)
  have HG:AnalyticAt ℂ (fun z:ℂ=>Gamma (2+2*z)) d:=HG1.comp (f:=fun z:ℂ=>2+2*z) (by fun_prop)
  have Hinv1:AnalyticAt ℂ (fun z:ℂ=>(Gamma (1/2+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  have Hinv2:AnalyticAt ℂ (fun z:ℂ=>(Gamma ((α-1/2:ℝ)+z))⁻¹) d:=(Complex.differentiable_one_div_Gamma.analyticAt _).comp (by fun_prop)
  unfold whole
  exact ((((HE.mul analyticAt_const).mul HG).mul (Hinv1.pow 2)).mul Hinv2).div analyticAt_const (by norm_num)

theorem agree (α:ℝ) (d:ℂ) (h:0<d.re) : whole α d = Cwide α d := by
  have hn:1+2*d≠0 := by
    intro e
    have H:=congrArg Complex.re e
    simp [Complex.mul_re] at H
    linarith
  unfold whole Cwide
  rw [show 2+2*d=1+2*d+1 by ring,Gamma_add_one _ hn]
  ring

theorem whole_identity(α:ℝ)(hα:1/2≤α)(d:ℂ)(hd:-1<d.re)(hd1:d.re<1):whole α d=CregB α d:=by
  let U:Set ℂ:={z | -1<z.re ∧ z.re<1}
  have hU:Convex ℝ U:=(convex_halfSpace_re_gt (-1)).inter (convex_halfSpace_re_lt 1)
  have hL:AnalyticOnNhd ℂ (whole α) U:=fun z hz=>whole_analytic α hα z hz.1 hz.2
  have hR:AnalyticOnNhd ℂ (CregB α) U:=fun z hz=>CregB_analytic α hα z (by linarith [hz.1]) (by linarith [hz.2]) (S_slit z (by linarith [hz.1]) (by linarith [hz.2]))
  have h0:(0:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ z in 𝓝[≠] (0:ℂ),whole α z=CregB α z:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(1:ℝ)/(n+2)
    have hy(n:ℕ):0<y n:=by dsimp [y];positivity
    have hy1(n:ℕ):y n<1:=by dsimp [y];apply (div_lt_iff₀ (by positivity)).mpr;linarith [Nat.cast_nonneg (α:=ℝ) n]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>(agree α _ (by simpa using hy n)).trans (Cwide_real (y n) α (hy n) (hy1 n) hα)⟩
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [← Complex.ofReal_zero,tendsto_ofReal_iff]
      simpa [y,one_div] using tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
    · exact Eventually.of_forall fun n=>by simpa using (ofReal_ne_zero.mpr (hy n).ne')
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hU.isPreconnected h0 hE ⟨hd,hd1⟩


#print axioms whole_identity
end FullStrip
