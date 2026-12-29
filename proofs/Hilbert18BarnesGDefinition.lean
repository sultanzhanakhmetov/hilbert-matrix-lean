import Hilbert18HurwitzComplexIntegrals
import Hilbert18HurwitzComplexReal
import Hilbert18BarnesReal
open Complex Set Filter
open scoped Topology
namespace Hilbert18BarnesGDefinition
open Hilbert18HurwitzComplexAnalytic Hilbert18HurwitzComplexReal Hilbert18HurwitzComplexIntegrals
set_option maxHeartbeats 1200000
noncomputable def G(z:ℂ):ℂ:=Complex.exp (LB z)

theorem G_analytic(z:ℂ)(hz:0<z.re):AnalyticAt ℂ G z:=(LB_analytic z hz).cexp'
theorem G_nonzero(z:ℂ):G z≠0:=Complex.exp_ne_zero _
theorem G_real(z:ℝ)(hz:0<z):G (z:ℂ)=(Hilbert18BarnesReal.barnesG z:ℂ):=by
  unfold G Hilbert18BarnesReal.barnesG
  rw [LB_real z hz,← Complex.ofReal_exp]
theorem G_one:G 1=1:=by
  rw [show (1:ℂ)=((1:ℝ):ℂ) by norm_num,G_real 1 (by norm_num),Hilbert18BarnesReal.barnes_one,Complex.ofReal_one]
theorem G_shift(z:ℂ)(hz:0<z.re):G (z+1)=Gamma z*G z:=by
  let U:Set ℂ:={w:ℂ|0<w.re}
  have hU:Convex ℝ U:=convex_halfSpace_re_gt 0
  have hL:AnalyticOnNhd ℂ (fun w=>G (w+1)) U:=by
    intro w hw
    have HP:0<(w+1).re:=by simp [Complex.add_re];change 0<w.re at hw;linarith
    exact (G_analytic (w+1) HP).comp (f:=fun z:ℂ=>z+1) (by fun_prop)
  have HD:DifferentiableOn ℂ Gamma U:=by
    intro w hw
    exact (Complex.differentiableAt_Gamma w (fun n H=>by have HH:=congrArg Complex.re H;simp at HH;change 0<w.re at hw;linarith [Nat.cast_nonneg (α:=ℝ) n])).differentiableWithinAt
  have hOp:IsOpen U:=isOpen_lt continuous_const Complex.continuous_re
  have hR:AnalyticOnNhd ℂ (fun w=>Gamma w*G w) U:=by
    intro w hw
    exact (HD.analyticAt (hOp.mem_nhds hw)).mul (G_analytic w hw)
  have h1:(1:ℂ)∈U:=by norm_num [U]
  have hE:∃ᶠ w in 𝓝[≠] (1:ℂ),G (w+1)=Gamma w*G w:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(1:ℝ)+1/(n+2)
    have hy(n:ℕ):0<y n:=by dsimp [y];positivity
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← Complex.ofReal_one,tendsto_ofReal_iff]
        have H:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
        simpa [y,one_div] using H.const_add (1:ℝ)
      · exact Eventually.of_forall (fun n=>by
          simp only [mem_compl_iff,mem_singleton_iff,y]
          intro h
          have H:=congrArg Complex.re h
          change 1+1/((n:ℝ)+2)=1 at H
          have H':0<(1:ℝ)/(n+2):=by positivity
          linarith)
    · rw [← Complex.ofReal_one,← Complex.ofReal_add,G_real _ (by linarith [hy n]),Gamma_ofReal,G_real _ (hy n),Hilbert18BarnesReal.barnes_shift _ (hy n),Complex.ofReal_mul]
  exact hL.eqOn_of_preconnected_of_frequently_eq hR hU.isPreconnected h1 hE hz
#print axioms G_analytic
#print axioms G_nonzero
#print axioms G_real
#print axioms G_one
#print axioms G_shift
end Hilbert18BarnesGDefinition
