import HilbertBinomialPower
import HilbertBetaMoments
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Filter Set Finset Complex MeasureTheory
open scoped Topology ENNReal
namespace HilbertEulerHypergeom
open HilbertPochhammer HilbertBetaMoments HilbertBinomialPower
set_option maxHeartbeats 1000000

theorem coeff_norm_summable (s z : ℂ) (hs : 0<s.re) (hz : ‖z‖<1) :
    Summable (fun n => ‖coeff s n‖*‖z‖^n) := by
  have hr : (‖z‖₊:ℝ≥0∞)<(series s).radius := by
    rw [series_radius s hs]
    exact ENNReal.coe_lt_coe.mpr (by exact_mod_cast hz)
  have H := (series s).summable_norm_mul_pow hr
  simpa [series,FormalMultilinearSeries.ofScalars_norm] using H

noncomputable def F (s t v z : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  (coeff s n*z^n)*((x:ℂ)^n*betaWeight t v x)

theorem F_bound (s t v z : ℂ) (n : ℕ) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    ‖F s t v z n x‖≤(‖coeff s n‖*‖z‖^n)*‖betaWeight t v x‖ := by
  unfold F
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1.le]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)) (by positivity)

theorem F_integrable (s t v z : ℂ) (ht : 0<t.re) (hv : 0<v.re) (n : ℕ) :
    IntegrableOn (F s t v z n) (Ioo (0:ℝ) 1) := by
  have H := (betaWeight_integrable t v ht hv).norm.const_mul (‖coeff s n‖*‖z‖^n)
  have hc : ContinuousOn (F s t v z n) (Ioo (0:ℝ) 1) := by
    apply continuousOn_const.mul
    apply (continuous_ofReal.pow n).continuousOn.mul
    unfold betaWeight
    apply ContinuousOn.mul
    · exact continuous_ofReal.continuousOn.cpow continuousOn_const fun x hx => ofReal_mem_slitPlane.mpr hx.1
    · exact (continuous_const.sub continuous_ofReal).continuousOn.cpow continuousOn_const fun x hx => by
        rw [← ofReal_one,← ofReal_sub,ofReal_mem_slitPlane]
        linarith [hx.2]
  apply Integrable.mono' H (hc.aestronglyMeasurable measurableSet_Ioo)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact F_bound s t v z n x hx

theorem F_norm_sum (s t v z : ℂ) (hs : 0<s.re) (ht : 0<t.re) (hv : 0<v.re) (hz : ‖z‖<1) :
    Summable (fun n=>∫ x in Ioo (0:ℝ) 1,‖F s t v z n x‖) := by
  let B := ∫ x in Ioo (0:ℝ) 1,‖betaWeight t v x‖
  have H := (coeff_norm_summable s z hs hz).mul_right B
  apply Summable.of_nonneg_of_le (fun n=>integral_nonneg (fun _=>norm_nonneg _)) _ H
  intro n
  dsimp [B]
  rw [← integral_const_mul]
  apply integral_mono_ae (F_integrable s t v z ht hv n).norm ((betaWeight_integrable t v ht hv).norm.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  exact F_bound s t v z n x hx

theorem F_tsum (s t v z : ℂ) (hs : 0<s.re) (hz : ‖z‖<1) (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) :
    ∑' n,F s t v z n x = powF s (z*x)*betaWeight t v x := by
  have hr : ‖z*(x:ℂ)‖<1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1.le]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx.2.le).trans_lt hz
  have H := (powF_hasSum s (z*x) hs hr).tsum_eq
  have E (n : ℕ) : F s t v z n x=(coeff s n*(z*x)^n)*betaWeight t v x := by
    unfold F
    rw [mul_pow]
    ring
  simp_rw [E,tsum_mul_right,H]

theorem hyper_coeff_ratio (s t v : ℂ) (n : ℕ) :
    ordinaryHypergeometricCoefficient s t (t+v) n=
    coeff s n*(rising t n/rising (t+v) n) := by
  unfold ordinaryHypergeometricCoefficient coeff
  simp only [rising_eval]
  ring

/-- Euler integral representation, with all analytic assumptions explicit:
positivity of the three relevant real parts, and a point inside the disk. -/
theorem euler_hypergeom (s t v z : ℂ) (hs : 0<s.re) (ht : 0<t.re) (hv : 0<v.re) (hz : ‖z‖<1) :
    betaIntegral t v*ordinaryHypergeometric s t (t+v) z =
    ∫ x in Ioo (0:ℝ) 1,powF s (z*x)*betaWeight t v x := by
  rw [ordinaryHypergeometric_eq_tsum,← tsum_mul_left]
  have E (n : ℕ) :
      betaIntegral t v*(ordinaryHypergeometricCoefficient s t (t+v) n • z^n)=
      ∫ x in Ioo (0:ℝ) 1,F s t v z n x := by
    unfold F
    rw [integral_const_mul,beta_moment_integral t v ht hv n,hyper_coeff_ratio,smul_eq_mul]
    ring
  change (∑' n : ℕ,betaIntegral t v*(ordinaryHypergeometricCoefficient s t (t+v) n • z^n))=_
  simp_rw [E]
  rw [integral_tsum_of_summable_integral_norm (F_integrable s t v z ht hv) (F_norm_sum s t v z hs ht hv hz)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  exact F_tsum s t v z hs hz x hx

#print axioms coeff_norm_summable
#print axioms euler_hypergeom
end HilbertEulerHypergeom
