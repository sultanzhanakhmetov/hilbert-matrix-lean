import GreenLogFunctional
import GreenSmoothSymbol
import FourierShiftSeries
import PowerSeriesUniqueness

open MeasureTheory Filter Set Complex NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenLogCoefficient
open GreenSmoothSymbol FourierShiftSeries FourierShiftFunctional
set_option maxHeartbeats 1000000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

noncomputable def pSymbol (n : ℕ) (x : ℝ) : ℂ := ((res x)^(n+1):ℝ)
noncomputable def logSym (r : ℝ) (x : ℝ) : ℂ := Real.log (1-r*res x)

theorem pSymbol_bound (n : ℕ) (x : ℝ) : ‖pSymbol n x‖≤4^n*res x := by
  unfold pSymbol
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (res_pos x).le _),pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (res_pos x).le (res_mem x).2 n) (res_pos x).le

theorem pSymbol_integrable (n : ℕ) : Integrable (pSymbol n) := by
  apply Integrable.mono' (res_integrable.const_mul (4^n))
  · unfold pSymbol res
    exact (by fun_prop : Measurable (fun x : ℝ => (((x^2+1/4)⁻¹)^(n+1):ℝ) : ℝ → ℂ)).aestronglyMeasurable
  · filter_upwards with x
    exact pSymbol_bound n x

theorem log_series (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) (x : ℝ) :
    HasSum (fun n => (logCoeff r n:ℂ)*pSymbol n x) (logSym r x) := by
  have HX : |r*res x|<1 := by
    rw [abs_of_nonneg (mul_nonneg hr (res_pos x).le)]
    exact (mul_le_mul_of_nonneg_left (res_mem x).2 hr).trans_lt hr4
  have H := (Real.hasSum_pow_div_log_of_abs_lt_one HX).neg
  have HR : HasSum (fun n => logCoeff r n*(res x)^(n+1)) (Real.log (1-r*res x)) := by
    convert H using 1
    · funext n
      unfold logCoeff
      rw [mul_pow]
      push_cast
      ring
    · ring
  have HH := Complex.ofRealCLM.hasSum HR
  convert HH using 1
  · funext n
    simp [pSymbol]

theorem logCoeff_bound (r : ℝ) (hr : 0≤r) (n : ℕ) : |logCoeff r n|≤r^(n+1) := by
  rw [logCoeff,abs_neg,abs_of_nonneg (by positivity)]
  apply div_le_self (by positivity)
  exact_mod_cast Nat.succ_pos n

theorem log_series_phi (b : ℝ) (hb : 0<b) (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) :
    Phi b (logSym r) = ∑' n, (logCoeff r n:ℂ)*Phi b (pSymbol n) := by
  let F := fun n x => (logCoeff r n:ℂ)*pSymbol n x
  have HF (n : ℕ) : Integrable (F n) := (pSymbol_integrable n).const_mul _
  have Hbound (n : ℕ) (x : ℝ) : ‖F n x‖≤r*(r*4)^n*res x := by
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have H := mul_le_mul (logCoeff_bound r hr n) (pSymbol_bound n x) (norm_nonneg _) (by positivity)
    exact H.trans_eq (by rw [pow_succ, mul_pow]; ring)
  have HL : Summable (fun n => ∫ x, ‖F n x‖) := by
    apply Summable.of_nonneg_of_le (fun n => integral_nonneg (fun _ => norm_nonneg _)) _
      (((summable_geometric_of_lt_one (by positivity : 0≤r*4) hr4).mul_left r).mul_right (∫ x, res x))
    intro n
    rw [← integral_const_mul]
    exact integral_mono (HF n).norm (res_integrable.const_mul _) (Hbound n)
  have H0 : Summable (fun n => ‖F n 0‖) := by
    apply Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => Hbound n 0)
      (((summable_geometric_of_lt_one (by positivity : 0≤r*4) hr4).mul_left r).mul_right (res 0))
  have H := Phi_series b hb F HF HL H0
  have E : (fun x => ∑' n, F n x)=logSym r := by
    funext x
    exact (log_series r hr hr4 x).tsum_eq
  rw [E] at H
  rw [H]
  apply tsum_congr
  intro n
  exact Phi_const_mul b (pSymbol n) (logCoeff r n:ℂ)

theorem log_trace_phi (α : ℝ) (ha : 1/2<α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    ((GreenLogTraceShift.logShift α ha.le s hs hs').trace:ℂ)=Phi (α-1/2) (logSym (1/4-s^2)) := by
  let f := logSym (1/4-s^2)
  have E : f=fun x => (LogFourierKernel.symbol s (1/2) x:ℂ) := by
    funext x
    change (Real.log (1-(1/4-s^2)*res x):ℂ)=_
    rw [GreenLogFunctional.logSymbol_eq]
    rfl
  have HF : Integrable f := by
    rw [E]
    exact Complex.ofRealCLM.integrable_comp (LogFourierKernel.symbol_integrable s (1/2) hs hs'.le)
  have HC : Continuous f := by
    rw [E]
    apply Complex.continuous_ofReal.comp
    unfold LogFourierKernel.symbol
    apply Continuous.log (Continuous.div (by fun_prop) (by fun_prop) (fun x => show x^2+(1/2:ℝ)^2≠0 by positivity))
    intro x
    change (x^2+s^2)/(x^2+(1/2)^2)≠0
    positivity
  have HE : ∀ x, f (-x)=f x := by intro x; rw [E]; unfold LogFourierKernel.symbol; dsimp only; rw [neg_sq]
  have HV : v f=fun t => (LogFourierKernel.v s (1/2) t:ℂ) := by
    funext t
    rw [E]
    exact (LogFourierKernel.inverse_fourier_v s (1/2) t hs hs'.le).symm
  have hv : Integrable (v f) := by
    rw [HV]
    exact Complex.ofRealCLM.integrable_comp (LogFourierKernel.v_integrable s (1/2) hs hs'.le)
  rw [Phi_eq (α-1/2) (by linarith) f HF HC HE hv]
  rw [GreenLogFunctional.logarithmic_test_fourier α ha.le s hs hs']
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  unfold FourierShiftFunctional.v f logSym res shift
  dsimp only
  ring


noncomputable def pTrace (α : ℝ) (ha : 1/2≤α) (n : ℕ) : ℝ :=
  ((diffSeries α ha).powerDifference (greenOp α ha) (greenOp (1/2) (by norm_num)) (n+1)).trace

theorem pTrace_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    |pTrace α ha n|≤((n:ℝ)+1)*4^n*(diffSeries α ha).bound := by
  have H := ((diffSeries α ha).powerDifference (greenOp α ha) (greenOp (1/2) (by norm_num)) (n+1)).trace_bound
  have H' := (diffSeries α ha).powerDifference_bound (greenOp α ha) (greenOp (1/2) (by norm_num))
    4 (by norm_num) (green_norm_bound α ha) (green_norm_bound (1/2) (by norm_num)) (n+1)
  exact H.trans (by simpa [Nat.cast_add,Nat.cast_one] using H')

noncomputable def phiConstant (b : ℝ) : ℝ :=
  2 + (2*Real.pi)⁻¹*(∫ x, res x)*(∫ t in Ioi (0:ℝ), ‖rest b t‖)

theorem phiConstant_nonneg (b : ℝ) : 0≤phiConstant b := by
  unfold phiConstant
  have H : 0≤∫ x, res x := integral_nonneg (fun x => (res_pos x).le)
  have H' : 0≤∫ t in Ioi (0:ℝ), ‖rest b t‖ := integral_nonneg (fun _ => norm_nonneg _)
  positivity

theorem pPhi_bound (b : ℝ) (hb : 0<b) (n : ℕ) :
    ‖Phi b (pSymbol n)‖≤4^n*phiConstant b := by
  have H := Phi_norm_bound b hb (pSymbol n) (pSymbol_integrable n)
  have HL : (∫ x, ‖pSymbol n x‖)≤4^n*(∫ x, res x) := by
    rw [← integral_const_mul]
    exact integral_mono (pSymbol_integrable n).norm (res_integrable.const_mul _) (pSymbol_bound n)
  have E : ‖pSymbol n 0‖=4^(n+1) := by
    unfold pSymbol res
    norm_num
  rw [E] at H
  refine H.trans ?_
  have HM := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left HL (by positivity : 0≤(2*Real.pi)⁻¹))
    (show 0≤∫ t in Ioi (0:ℝ), ‖rest b t‖ from integral_nonneg (fun _ => norm_nonneg _))
  unfold phiConstant
  rw [pow_succ]
  linarith only [HM]

theorem log_trace_series (α : ℝ) (ha : 1/2≤α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    (GreenLogTraceShift.logShift α ha s hs hs').trace =
      ∑' n, logCoeff (1/4-s^2) n*pTrace α ha n := by
  rw [GreenLogTraceShift.logShift,logDifference,combine_trace]
  simp_rw [logPiece,scale_trace,pTrace]

theorem log_compare (α : ℝ) (ha : 1/2<α) (r : ℝ) (hr : 0<r) (hr4 : r*4<1) :
    (∑' n, logCoeff r n*pTrace α ha.le n)=
      ∑' n, logCoeff r n*(Phi (α-1/2) (pSymbol n)).re := by
  let s := Real.sqrt (1/4-r)
  have hs : 0<s := Real.sqrt_pos.2 (by linarith)
  have hsq : s^2=1/4-r := Real.sq_sqrt (by linarith)
  have hs' : s<1/2 := by nlinarith
  have E : 1/4-s^2=r := by linarith
  have H := log_trace_phi α ha s hs hs'
  rw [log_trace_series,E,log_series_phi (α-1/2) (by linarith) r hr.le hr4] at H
  have HS : Summable (fun n => (logCoeff r n:ℂ)*Phi (α-1/2) (pSymbol n)) := by
    apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity : 0≤r*4) hr4).mul_left
      (r*phiConstant (α-1/2)))
    intro n
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have H' := mul_le_mul (logCoeff_bound r hr.le n) (pPhi_bound (α-1/2) (by linarith) n) (norm_nonneg _) (by positivity)
    refine H'.trans_eq ?_
    change r^(n+1)*(4^n*phiConstant (α-1/2))=r*phiConstant (α-1/2)*(r*4)^n
    rw [pow_succ,mul_pow]
    ring
  have HR := Complex.reCLM.hasSum HS.hasSum
  have Hreal := congrArg Complex.re H
  simp only [Complex.ofReal_re] at Hreal
  have Hsum : (∑' n, logCoeff r n*(Phi (α-1/2) (pSymbol n)).re) =
      (∑' n, (logCoeff r n:ℂ)*Phi (α-1/2) (pSymbol n)).re := by
    change HasSum (fun n => ((logCoeff r n:ℂ)*Phi (α-1/2) (pSymbol n)).re) _ at HR
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at HR
    exact HR.tsum_eq
  exact Hreal.trans Hsum.symm

/-- Comparing the real log Taylor coefficients gives the desired
trace formula for every monomial. -/
theorem monomial_trace_phi (α : ℝ) (ha : 1/2<α) (n : ℕ) :
    pTrace α ha.le n=(Phi (α-1/2) (pSymbol n)).re := by
  let A := fun n : ℕ => (pTrace α ha.le n-(Phi (α-1/2) (pSymbol n)).re)/(((n:ℝ)+1)*4^n)
  let C := (diffSeries α ha.le).bound+phiConstant (α-1/2)
  have hC (n : ℕ) : |A n|≤C := by
    unfold A C
    have hd : 0<((n:ℝ)+1)*4^n := by positivity
    rw [abs_div,abs_of_pos hd]
    apply (div_le_iff₀ hd).mpr
    have H0 := abs_sub_le (pTrace α ha.le n) 0 (Phi (α-1/2) (pSymbol n)).re
    simp only [sub_zero,zero_sub,abs_neg] at H0
    have H := H0.trans (add_le_add (pTrace_bound α ha.le n)
      ((Complex.abs_re_le_norm _).trans (pPhi_bound (α-1/2) (by linarith) n)))
    -- bound by replacing 4^n by (n+1)*4^n in the second term
    have H' := mul_le_mul_of_nonneg_right
      (show (1:ℝ)≤(n:ℝ)+1 by linarith [show 0≤(n:ℝ) by positivity]) (mul_nonneg (by positivity : 0≤(4:ℝ)^n) (phiConstant_nonneg (α-1/2)))
    nlinarith only [H,H']
  have heq (t : ℝ) (ht : 0<t) (htδ : t<1) (ht1 : t<1) : (∑' n, A n*t^n)=0 := by
    let r := t/4
    have hr : 0<r := by dsimp [r]; positivity
    have hr4 : r*4<1 := by dsimp [r]; linarith
    have H := log_compare α ha r hr hr4
    have HS1 : Summable (fun n => logCoeff r n*pTrace α ha.le n) := by
      apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity : 0≤r*4) hr4).mul_left
        (r*(diffSeries α ha.le).bound))
      intro n
      rw [Real.norm_eq_abs,abs_mul,logCoeff,abs_neg,abs_of_nonneg (by positivity)]
      have H' := mul_le_mul_of_nonneg_left (pTrace_bound α ha.le n) (by positivity : 0≤r^(n+1)/(n+1:ℕ))
      refine H'.trans_eq ?_
      push_cast
      rw [pow_succ,mul_pow]
      field_simp [show (n:ℝ)+1≠0 by positivity]
      <;> ring
    have HS2 : Summable (fun n => logCoeff r n*(Phi (α-1/2) (pSymbol n)).re) := by
      apply Summable.of_norm_bounded ((summable_geometric_of_lt_one (by positivity : 0≤r*4) hr4).mul_left
        (r*phiConstant (α-1/2)))
      intro n
      rw [Real.norm_eq_abs,abs_mul]
      have H' := mul_le_mul (logCoeff_bound r hr.le n)
        ((Complex.abs_re_le_norm _).trans (pPhi_bound (α-1/2) (by linarith) n)) (abs_nonneg _) (by positivity)
      refine H'.trans_eq ?_
      change r^(n+1)*(4^n*phiConstant (α-1/2))=r*phiConstant (α-1/2)*(r*4)^n
      rw [pow_succ,mul_pow]
      ring
    have HH := HS1.tsum_sub HS2
    rw [H,sub_self] at HH
    have E (n : ℕ) : logCoeff r n*pTrace α ha.le n-logCoeff r n*(Phi (α-1/2) (pSymbol n)).re =
        -r*(A n*t^n) := by
      unfold A logCoeff
      push_cast
      rw [pow_succ]
      have Eq : r^n*4^n=t^n := by rw [← mul_pow,show r*4=t by dsimp [r]; ring]
      rw [← Eq]
      field_simp [show (n:ℝ)+1≠0 by positivity,show (4:ℝ)^n≠0 by positivity]
      <;> ring
    simp_rw [E,tsum_mul_left] at HH
    exact (mul_eq_zero.mp HH).resolve_left (neg_ne_zero.mpr hr.ne')
  have H := PowerSeriesUniqueness.zero_coefficients A C 1 hC (by norm_num) heq n
  unfold A at H
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp H).resolve_right (by positivity))

#print axioms monomial_trace_phi
#print axioms pSymbol_integrable
#print axioms log_series_phi
#print axioms log_trace_phi
end GreenLogCoefficient
