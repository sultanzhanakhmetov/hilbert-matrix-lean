import Hilbert18MinusAbelAsymptotic
import ReferenceAbelNormalized
open MeasureTheory Set Filter Complex
open scoped Topology
namespace Hilbert18MinusAbelNormalized
open Hilbert18MinusAbelIntegral Hilbert18MinusAbelAsymptotic Hilbert18MinusAbelLimit Hilbert18MinusReferenceMoments Hilbert18MinusKernel ReferenceAbelNormalized
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
noncomputable def L (a:ℝ):ℝ:=w0 a*(Real.log 4+Real.eulerMascheroniConstant)+(∫ t in Ioi (0:ℝ),LIntegrand a t)+HilbertBelowSymbol.f ((beta a)) 0/4

theorem abel_series_real (a r : ℝ) (ha:0≤a) (ha1:True) (hr0 : 0≤r) (hr : r<1) :
    (∑' n : ℕ, b a (2*n)*r^(2*n))=∫ t in Ioi (0:ℝ), integrand a r t := by
  have Hnorm := Aterm_integral_norm_summable a r ha ha1 hr0 hr
  have Hs : Summable (fun n : ℕ => ∫ t, Aterm a r n t) :=
    Summable.of_norm_bounded Hnorm (fun _ => norm_integral_le_integral_norm _)
  have E (n : ℕ) : (b a (2*n):ℂ)*(r:ℂ)^(2*n)=∫ t, Aterm a r n t := by
    rw [b_fourier a ha ha1,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with t
    unfold Aterm
    ring
  have Hs' : Summable (fun n : ℕ => (b a (2*n):ℂ)*(r:ℂ)^(2*n)) :=
    Hs.congr (fun n => (E n).symm)
  have HH := Complex.reCLM.hasSum Hs'.hasSum
  rw [reference_abel_integral a r ha ha1 hr0 hr] at HH
  have Hreal : HasSum (fun n : ℕ => b a (2*n)*r^(2*n)) (∫ t in Ioi (0:ℝ), integrand a r t) := by
    convert HH using 1
    funext n
    simp [← Complex.ofReal_pow,← Complex.ofReal_mul]
  exact Hreal.tsum_eq

/-- The article's Abel-regularized linear trace asymptotic with the
correct constant (before the signed unsmoothing step). -/

theorem abel_linear_constant (a:ℝ) (ha:0≤a) (ha1:True):
    Tendsto (fun r:ℝ=>(∑' n:ℕ,b a (2*n)*r^(2*n))+w0 a*Real.log (-2*Real.log r))
      (𝓝[<] (1:ℝ)) (𝓝 (L a-Real.eulerMascheroniConstant*w0 a)):=by
  have H := (reference_abel_asymptotic a ha ha1).add (log_normalize_limit.const_mul (w0 a))
  have E : (∫ t in Ioi (0:ℝ),LIntegrand a t)+w0 a*Real.log 2+
      HilbertBelowSymbol.f ((beta a)) 0/4+w0 a*Real.log 2=L a-Real.eulerMascheroniConstant*w0 a:=by
    unfold L
    rw [show Real.log 4=Real.log 2+Real.log 2 by rw [← Real.log_mul (by norm_num) (by norm_num)];norm_num]
    ring
  rw [E] at H
  apply H.congr'
  filter_upwards [near_one] with r hr
  rw [abel_series_real a r ha ha1 hr.1.le hr.2]
  ring

#print axioms abel_series_real
#print axioms abel_linear_constant
end Hilbert18MinusAbelNormalized
