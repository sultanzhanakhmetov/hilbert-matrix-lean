import GreenLogTraceShift
import LogFourierKernel
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

open MeasureTheory Set Filter Finset NuclearTrace NuclearSeries GreenTraceShift GreenTruncation
open scoped Topology InnerProductSpace ENNReal
namespace GreenLogFunctional
open InfiniteGreenSpectral DualHahnOrthogonality DualHahnHilbertBasis
set_option maxHeartbeats 1000000
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

section OperatorLog
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

noncomputable def opLog (A : H →L[ℝ] H) (r : ℝ) : H →L[ℝ] H :=
  ∑' n, logCoeff r n • A^(n+1)

theorem opLog_summable (A : H →L[ℝ] H) (r : ℝ) (hr : 0≤r) (hA : ‖A‖≤4) (hr4 : r*4<1) :
    Summable (fun n => logCoeff r n • A^(n+1)) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (by positivity : 0≤r*4) hr4 |>.mul_left (r*4))
  intro n
  rw [norm_smul,Real.norm_eq_abs,logCoeff,abs_neg,abs_of_nonneg (by positivity)]
  have Hp : ‖A^(n+1)‖≤4^(n+1) :=
    (norm_pow_le' A (Nat.succ_pos n)).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)
  calc
    _ ≤ (r^(n+1)/(n+1:ℕ))*4^(n+1) := mul_le_mul_of_nonneg_left Hp (by positivity)
    _ ≤ r^(n+1)*4^(n+1) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply div_le_self (by positivity)
      exact_mod_cast Nat.succ_pos n
    _ = _ := by rw [← mul_pow,pow_succ']

theorem opLog_difference (A B : H →L[ℝ] H) (r : ℝ) (hr : 0≤r) (hA : ‖A‖≤4)
    (hB : ‖B‖≤4) (hr4 : r*4<1) :
    opLog A r-opLog B r=∑' n, logCoeff r n • (A^(n+1)-B^(n+1)) := by
  unfold opLog
  rw [← (opLog_summable A r hr hA hr4).tsum_sub (opLog_summable B r hr hB hr4)]
  simp only [smul_sub]
end OperatorLog

theorem greenMult_norm (α : ℝ) : ‖greenMult α‖≤4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  exact (Lp.norm_smul_le (RLp α) f).trans
    (mul_le_mul_of_nonneg_right (RLp_norm_bound α) (norm_nonneg _))

theorem greenMult_ae (α : ℝ) (f : SpectralSpace α) :
    greenMult α f =ᵐ[spectralY α] fun y => R y * f y := by
  change RLp α • f =ᵐ[spectralY α] _
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (RLp α) f,(R_memLp α).coeFn_toLp] with y hy hR
  change RLp α y=R y at hR
  simpa [hR,Pi.smul_apply,smul_eq_mul] using hy

theorem greenMult_power_ae (α : ℝ) (m : ℕ) (f : SpectralSpace α) :
    (greenMult α^m) f =ᵐ[spectralY α] fun y => (R y)^m*f y := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change greenMult α ((greenMult α^m) f) =ᵐ[spectralY α] _
    filter_upwards [greenMult_ae α ((greenMult α^m) f),ih] with y hy H
    rw [hy,H,pow_succ']
    ring

theorem partial_log_ae (α r : ℝ) (f : SpectralSpace α) (n : ℕ) :
    (∑ k ∈ range n, logCoeff r k • ((greenMult α^(k+1)) f) : SpectralSpace α) =ᵐ[spectralY α]
      fun y => (∑ k ∈ range n, logCoeff r k * (R y)^(k+1))*f y := by
  induction n with
  | zero => simpa using (Lp.coeFn_zero ℝ 2 (spectralY α))
  | succ n ih =>
    rw [Finset.sum_range_succ]
    filter_upwards [Lp.coeFn_add (∑ k ∈ range n, logCoeff r k • ((greenMult α^(k+1)) f))
      (logCoeff r n • (greenMult α^(n+1)) f),
      Lp.coeFn_smul (logCoeff r n) ((greenMult α^(n+1)) f),greenMult_power_ae α (n+1) f,ih] with y H1 H2 H3 H4
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at H1 H2
    rw [H1,H2,H3,H4,Finset.sum_range_succ]
    ring

/-- The norm-convergent operator logarithm acts as the actual scalar
logarithm in the continuous dual Hahn spectral representation. -/
theorem logMult_ae (α r : ℝ) (hr : 0≤r) (hr4 : r*4<1) (f : SpectralSpace α) :
    opLog (greenMult α) r f =ᵐ[spectralY α] fun y => Real.log (1-r*R y)*f y := by
  have hs := (ContinuousLinearMap.apply ℝ (SpectralSpace α) f).hasSum
    (opLog_summable (greenMult α) r hr (greenMult_norm α) hr4).hasSum
  change HasSum (fun k => (logCoeff r k • greenMult α^(k+1)) f) (opLog (greenMult α) r f) at hs
  have HT : Tendsto (fun n => (∑ k ∈ range n, logCoeff r k • (greenMult α^(k+1)) f : SpectralSpace α))
      atTop (𝓝 (opLog (greenMult α) r f)) := by
    simpa only [ContinuousLinearMap.smul_apply] using hs.tendsto_sum_nat
  obtain ⟨φ,hφ,hφae⟩ := (tendstoInMeasure_of_tendsto_Lp HT).exists_seq_tendsto_ae
  have Hpartial : ∀ᵐ y ∂spectralY α, ∀ n : ℕ,
    (∑ k ∈ range n, logCoeff r k • ((greenMult α^(k+1)) f) : SpectralSpace α) y =
      (∑ k ∈ range n, logCoeff r k*(R y)^(k+1))*f y := ae_all_iff.mpr (partial_log_ae α r f)
  filter_upwards [hφae,Hpartial] with y hy hpartial
  have HR := R_bounds y
  have hx : |r*R y|<1 := by
    rw [abs_of_nonneg (mul_nonneg hr HR.1)]
    exact (mul_le_mul_of_nonneg_left HR.2 hr).trans_lt hr4
  have HS := (Real.hasSum_pow_div_log_of_abs_lt_one hx).neg
  have HS' : HasSum (fun k => logCoeff r k*(R y)^(k+1)) (Real.log (1-r*R y)) := by
    convert HS using 1
    · funext k
      unfold logCoeff
      rw [mul_pow]
      push_cast
      ring
    · ring
  have Hlim := (HS'.tendsto_sum_nat.mul_const (f y)).comp hφ.tendsto_atTop
  have Hlim' : Tendsto (fun n => (∑ k ∈ range (φ n), logCoeff r k • ((greenMult α^(k+1)) f) : SpectralSpace α) y)
      atTop (𝓝 (Real.log (1-r*R y)*f y)) := by
    exact Hlim.congr (fun n => (hpartial (φ n)).symm)
  exact tendsto_nhds_unique hy Hlim'


theorem green_power_conj (α : ℝ) (ha : 1/2≤α) (m : ℕ) (x : Seq) :
    (greenOp α ha^m) x =
      (hilbertBasis α ha).repr ((greenMult α^m) ((hilbertBasis α ha).repr.symm x)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',pow_succ']
    change greenOp α ha ((greenOp α ha^m) x) =
      (hilbertBasis α ha).repr (greenMult α ((greenMult α^m) ((hilbertBasis α ha).repr.symm x)))
    rw [ih]
    change (hilbertBasis α ha).repr (greenMult α ((hilbertBasis α ha).repr.symm
      ((hilbertBasis α ha).repr ((greenMult α^m) ((hilbertBasis α ha).repr.symm x))))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]

theorem green_log_conj (α : ℝ) (ha : 1/2≤α) (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) (x : Seq) :
    opLog (greenOp α ha) r x =
      (hilbertBasis α ha).repr (opLog (greenMult α) r ((hilbertBasis α ha).repr.symm x)) := by
  let L := (hilbertBasis α ha).repr.toLinearIsometry.toContinuousLinearMap
  have H1 := (ContinuousLinearMap.apply ℝ Seq x).hasSum
    (opLog_summable (greenOp α ha) r hr (green_norm_bound α ha) hr4).hasSum
  have H2 := (L.comp (ContinuousLinearMap.apply ℝ (SpectralSpace α) ((hilbertBasis α ha).repr.symm x))).hasSum
    (opLog_summable (greenMult α) r hr (greenMult_norm α) hr4).hasSum
  change HasSum (fun n => (logCoeff r n • (greenOp α ha^(n+1))) x) (opLog (greenOp α ha) r x) at H1
  change HasSum (fun n => (hilbertBasis α ha).repr ((logCoeff r n • (greenMult α^(n+1))) ((hilbertBasis α ha).repr.symm x)))
    ((hilbertBasis α ha).repr (opLog (greenMult α) r ((hilbertBasis α ha).repr.symm x))) at H2
  have E : (fun n : ℕ => (hilbertBasis α ha).repr ((logCoeff r n • (greenMult α^(n+1))) ((hilbertBasis α ha).repr.symm x))) =
      fun n => (logCoeff r n • (greenOp α ha^(n+1))) x := by
    funext n
    rw [ContinuousLinearMap.smul_apply,ContinuousLinearMap.smul_apply,map_smul,green_power_conj]
  rw [E] at H2
  exact H1.unique H2

theorem green_log_spectral (α : ℝ) (ha : 1/2≤α) (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) (x : Seq) :
    (hilbertBasis α ha).repr.symm (opLog (greenOp α ha) r x) =ᵐ[spectralY α]
      fun y => Real.log (1-r*R y)*((hilbertBasis α ha).repr.symm x) y := by
  rw [green_log_conj α ha r hr hr4 x,LinearIsometryEquiv.symm_apply_apply]
  exact logMult_ae α r hr hr4 _

theorem logShift_actual (α : ℝ) (ha : 1/2≤α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    (GreenLogTraceShift.logShift α ha s hs hs').op =
      opLog (greenOp α ha) (1/4-s^2)-opLog (greenOp (1/2) (by norm_num)) (1/4-s^2) := by
  rw [GreenLogTraceShift.logShift,logDifference_op _ _ _ (green_diff_eq α ha).symm]
  exact (opLog_difference _ _ _ (by nlinarith) (green_norm_bound α ha)
    (green_norm_bound (1/2) (by norm_num)) (by nlinarith [sq_pos_of_pos hs])).symm

theorem logSymbol_eq (s x : ℝ) :
    LogFourierKernel.symbol s (1/2) x = Real.log (1-(1/4-s^2)*(x^2+1/4)⁻¹) := by
  unfold LogFourierKernel.symbol
  have H : 0<x^2+1/4 := by positivity
  congr 1
  field_simp [H.ne']
  <;> ring

/-- Full angular-frequency Fourier trace identity for the logarithmic test
functions, with the actual scalar multiplier certified above. -/
theorem logarithmic_test_fourier (α : ℝ) (ha : 1/2≤α) (s : ℝ) (hs : 0<s) (hs' : s<1/2) :
    ((GreenLogTraceShift.logShift α ha s hs hs').trace:ℂ) =
      ∫ t in Ioi (0:ℝ), ((2*Real.pi)⁻¹ • ∫ x : ℝ,
        Complex.exp (((x*t:ℝ):ℂ)*Complex.I)*
          (Real.log (1-(1/4-s^2)*(x^2+1/4)⁻¹):ℂ)) *
        (((Real.exp (-(α-1/2)*t)-1)/(1-Real.exp (-t)):ℝ):ℂ) := by
  rw [GreenLogTraceShift.logarithmic_trace_shift,← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have E := LogFourierKernel.inverse_fourier_v s (1/2) t hs hs'.le
  simp_rw [logSymbol_eq] at E
  dsimp only
  rw [← E,LogFourierKernel.v_eq hs'.le ht]
  push_cast
  congr 2
  ring

#print axioms green_log_spectral
#print axioms logShift_actual
#print axioms logarithmic_test_fourier
#print axioms opLog_difference
#print axioms logMult_ae
end GreenLogFunctional
