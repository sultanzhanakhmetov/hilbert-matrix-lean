import HilbertCriticalRegularAmplitude
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open Filter Set Complex
open scoped Topology
namespace HilbertCriticalGammaDerivative
open HilbertCriticalRegularAmplitude HilbertWaveFrequency
set_option maxHeartbeats 1500000

theorem gamma_deriv_real (b:ℝ) (hb:0<b) :
    deriv Complex.Gamma (b:ℂ)=((deriv Real.Gamma b:ℝ):ℂ) := by
  have HC : DifferentiableAt ℂ Complex.Gamma (b:ℂ) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    have H:=congrArg Complex.re hm
    simp at H
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have HR : DifferentiableAt ℝ Real.Gamma b := by
    apply Real.differentiableAt_Gamma
    intro m hm
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have HD := HC.hasDerivAt.scomp b (ofReal_hasDeriv b)
  have HE := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt b HR.hasDerivAt
  have HF : (fun t:ℝ=>Complex.Gamma (t:ℂ))=fun t:ℝ=>(Real.Gamma t:ℂ) := by funext t;exact Complex.Gamma_ofReal t
  change HasDerivAt (fun t:ℝ=>Complex.Gamma (t:ℂ)) (1 • deriv Complex.Gamma (b:ℂ)) b at HD
  rw [one_smul,HF] at HD
  have H: HasDerivAt (fun t:ℝ=>(Real.Gamma t:ℂ)) ((deriv Real.Gamma b:ℝ):ℂ) b:=by simpa using HE
  exact HD.unique H

theorem gamma_line_zero (b k:ℝ) (hb:0<b) :
    HasDerivAt (fun t:ℝ=>Complex.Gamma ((b:ℂ)+(k*t:ℝ)*I))
      (((deriv Real.Gamma b:ℝ):ℂ)*(k:ℂ)*I) 0 := by
  have H:=line_gamma_deriv b k 0 hb
  simpa only [mul_zero,ofReal_zero,zero_mul,add_zero,gamma_deriv_real b hb] using H

theorem real_gamma_diff (b:ℝ) (hb:0<b) : DifferentiableAt ℝ Real.Gamma b :=
  Real.differentiableAt_Gamma (fun m hm=>by linarith [Nat.cast_nonneg (α:=ℝ) m])

theorem digamma_half_relation : ψ 1-ψ (1/2)=2*Real.log 2 := by
  have H1:HasDerivAt Real.Gamma (deriv Real.Gamma (1/2)) (1/2):=(real_gamma_diff _ (by norm_num)).hasDerivAt
  have H2:HasDerivAt Real.Gamma (deriv Real.Gamma 1) 1:=(real_gamma_diff _ (by norm_num)).hasDerivAt
  have HL:=H1.mul (H2.comp_of_eq (1/2) ((hasDerivAt_id (1/2:ℝ)).add_const (1/2:ℝ)) (by norm_num))
  have HR1:=H2.comp_of_eq (1/2) ((hasDerivAt_id (1/2:ℝ)).const_mul (2:ℝ)) (by norm_num)
  have HR2:HasDerivAt (fun t:ℝ=>(2:ℝ)^(1-2*t)) (-2*Real.log 2) (1/2) := by
    have Hexp := ((hasDerivAt_const (1/2:ℝ) (1:ℝ)).sub ((hasDerivAt_id (1/2:ℝ)).const_mul 2)).const_mul (Real.log 2)
    have H:= Hexp.exp
    convert H using 1
    · funext t;rw [Real.rpow_def_of_pos (by norm_num : 0<(2:ℝ))]; congr 1 <;> simp <;> ring
    · norm_num <;> ring
  have HR := (HR1.mul HR2).mul_const (Real.sqrt Real.pi)
  have HD : HasDerivAt (fun t:ℝ=>Real.Gamma t*Real.Gamma (t+1/2))
      ((2*deriv Real.Gamma 1-2*Real.log 2)*Real.sqrt Real.pi) (1/2) := by
    convert HR using 1
    · funext t;exact Real.Gamma_mul_Gamma_add_half t
    · norm_num [Real.Gamma_one] <;> ring <;> simp
  have HE := HL.unique HD
  norm_num [Real.Gamma_one,Real.Gamma_one_half_eq] at HE
  unfold ψ
  rw [Real.Gamma_one,Real.Gamma_one_half_eq,div_one]
  have hs:0<Real.sqrt Real.pi:=Real.sqrt_pos.2 Real.pi_pos
  field_simp [hs.ne']
  nlinarith only [HE]
#print axioms gamma_deriv_real
#print axioms gamma_line_zero
#print axioms real_gamma_diff
#print axioms digamma_half_relation
end HilbertCriticalGammaDerivative
