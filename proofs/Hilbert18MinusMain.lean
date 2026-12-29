import Hilbert18MinusLogLimit
import HilbertCriticalGramPos
open Filter Set
open scoped Topology InnerProductSpace
namespace Hilbert18MinusMain
open Hilbert18MinusLogLimit Hilbert18MinusLinearTrace HilbertBelowGram HilbertBelowSymbol HilbertBelowSymbolDerivative Hilbert18MinusAbelNormalized Hilbert18MinusOffDiagonalMoment Hilbert18MinusKernel HilbertStatement
open LogEmbeddingFiniteDerivative LogEmbeddingExpCorrection GreenSpectralExp GreenSpectralCoercive FiniteCompressionPositive PositiveGramPosDef FiniteExpDerivative
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
local instance : Nontrivial GreenTraceShift.Seq := ⟨⟨lp.single 2 0 (1:ℝ),0,by
  intro H
  have E:=congrArg (fun x:GreenTraceShift.Seq=>x 0) H
  simp at E⟩⟩

theorem det_pos (β α:ℝ) (hβ:β<1) (hα:1/2≤α) (n:ℕ):0<detHilbert n α β:=by
  have hU:=U_smooth β hβ
  have hW:=expSym_smooth 1 (U β) hU
  obtain ⟨m,hm0,hm1,hm⟩:=expSym_lower 1 (U β) hU
  have HP:=compression_posDef (sb n) (sb_orthonormal n) _
    (smooth_adjoint α hα _ hW) m hm0 (smooth_lower α hα _ hW m hm)
  have E:expCompression (sb n) (GreenSmoothFunctional.smoothOp α hα (U β)) 1=
    compression (sb n) (GreenSmoothFunctional.smoothOp α hα (expSym 1 (U β))) := by
    unfold expCompression
    rw [smooth_exp_scaled α hα (U β) hU]
    rfl
  rw [← E] at HP
  rw [← exp_compression_det β α hβ hα n]
  exact HP.det_pos

noncomputable def C (d α:ℝ):ℝ:=Real.exp (L d+Hilbert18MinusLinearTrace.J d (α-1/2)+Qw d)

theorem below_main_n (d α:ℝ) (hd:0≤d) (hd1:True) (hα:1/2≤α):
    Tendsto (fun n:ℕ=>detHilbert n α ((beta d))/((n:ℝ)^(w0 d)*C d α)) atTop (𝓝 1):=by
  have H:= (Real.continuous_exp.continuousAt.tendsto.comp (logdet_below d α hd hd1 hα)).div_const (C d α)
  have Hc:0<C d α:=Real.exp_pos _
  have Hlim : Real.exp (L d+Hilbert18MinusLinearTrace.J d (α-1/2)+Qw d)/C d α=1:=div_self Hc.ne'
  rw [Hlim] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  change Real.exp (Real.log (detHilbert n α ((beta d)))-w0 d*Real.log (n:ℝ))/C d α=_
  rw [Real.exp_sub,Real.exp_log (det_pos _ α (beta_lt_one d) hα n),mul_comm (w0 d),← Real.rpow_def_of_pos hnp]
  ring

#print axioms det_pos
#print axioms below_main_n
end Hilbert18MinusMain
