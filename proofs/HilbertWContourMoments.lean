import HilbertAnalyticAmplitude
import HilbertStripContour
import HilbertPolyExpIntegrable
open Filter Set Complex MeasureTheory Metric
open scoped Topology
namespace HilbertWContourMoments
open HilbertAnalyticAmplitude HilbertReflectedPole HilbertStripContour HilbertPolyExpIntegrable
set_option maxHeartbeats 1000000

noncomputable def moment (a : ℝ) (m : ℕ) (z : ℂ) : ℂ := z^m*Wc a z
noncomputable def wave (a : ℝ) (m : ℕ) (T : ℝ) (z : ℂ) : ℂ := Complex.exp (I*(T:ℂ)*z)*moment a m z

theorem moment_strip_norm (a r : ℝ) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ z:ℂ, |z.im|≤r→‖moment a m z‖≤C*major m (Real.pi/2) z.re := by
  obtain ⟨C,hC,H⟩ := Wc_closed_strip a r hr hr'
  refine ⟨C,hC,?_⟩
  intro z hz
  have Hnorm : ‖z‖≤1+|z.re| := by
    have E := norm_add_le (z.re:ℂ) ((z.im:ℂ)*I)
    rw [Complex.re_add_im, norm_mul, norm_I, mul_one, Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs] at E
    linarith
  unfold moment major
  rw [norm_mul,norm_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) Hnorm m) (H z hz) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem moment_shift (a r T : ℝ) (hr : 0<r) (hr' : r<1/2) (hT : 0≤T) (m : ℕ) :
    (∫ x:ℝ,wave a m T (point x 0))=(∫ x:ℝ,wave a m T (point x r)) := by
  obtain ⟨C,hC,H⟩:=moment_strip_norm a r hr hr' m
  obtain ⟨D,hD,J⟩:=major_bound (m+2) (Real.pi/2) (by positivity)
  apply strip_shift _ _ (C*D) hr.le (by positivity)
  · intro z hz hz'
    have hzi : |z.im|<1/2 := by rw [abs_of_nonneg hz];linarith
    unfold wave moment
    exact (by fun_prop : AnalyticAt ℂ (fun z:ℂ=>Complex.exp (I*(T:ℂ)*z)) z).mul
      ((by fun_prop : AnalyticAt ℂ (fun z:ℂ=>z^m) z).mul (Wc_analytic a z hzi))
  · intro z hz hz'
    unfold wave
    rw [norm_mul,Complex.norm_exp]
    have E : (I*(T:ℂ)*z).re= -T*z.im := by simp [Complex.mul_re,Complex.mul_im]
    rw [E]
    have Hexp : Real.exp (-T*z.im)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have HH := H z (by simpa [abs_of_nonneg hz] using hz')
    have JJ := J z.re
    have J1 : major (m+2) (Real.pi/2) z.re≤D := JJ.trans (by
      have E1 : Real.exp (-(Real.pi/2/2)*|z.re|)≤1 := Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg z.re,Real.pi_pos])
      simpa using mul_le_mul_of_nonneg_left E1 hD.le)
    have P : (1+z.re^2)*major m (Real.pi/2) z.re≤major (m+2) (Real.pi/2) z.re := by
      unfold major
      rw [pow_add]
      have PE : 1+z.re^2≤(1+|z.re|)^2 := by nlinarith [sq_abs z.re,abs_nonneg z.re]
      calc
        _ ≤ (1+|z.re|)^2*((1+|z.re|)^m*Real.exp (-(Real.pi/2)*|z.re|)) :=
          mul_le_mul_of_nonneg_right PE (by positivity)
        _ = _ := by ring
    have HM : major m (Real.pi/2) z.re≤D/(1+z.re^2) := by
      apply (le_div_iff₀ (by positivity : 0<1+z.re^2)).2
      rw [mul_comm]
      exact P.trans J1
    calc
      _ ≤ ‖moment a m z‖ := by simpa using mul_le_mul_of_nonneg_right Hexp (norm_nonneg _)
      _ ≤ C*major m (Real.pi/2) z.re := HH
      _ ≤ C*(D/(1+z.re^2)) := mul_le_mul_of_nonneg_left HM hC.le
      _ = _ := by ring

theorem moment_fourier_decay (a r : ℝ) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ T≥0,
      ‖∫ x:ℝ,Complex.exp (((x*T:ℝ):ℂ)*I)*(x:ℂ)^m*Wc a (x:ℂ)‖≤C*Real.exp (-r*T) := by
  obtain ⟨C,hC,H⟩ := moment_strip_norm a r hr hr' m
  let JI := ∫ x:ℝ,major m (Real.pi/2) x
  have hI : 0≤JI := integral_nonneg (fun x=>by unfold major;positivity)
  refine ⟨1+C*JI,by positivity,?_⟩
  intro T hT
  have E : (∫ x:ℝ,Complex.exp (((x*T:ℝ):ℂ)*I)*(x:ℂ)^m*Wc a (x:ℂ)) =
    ∫ x:ℝ,wave a m T (point x 0) := by
    apply integral_congr_ae
    filter_upwards with x
    unfold wave moment point
    simp
    ring
  rw [E,moment_shift a r T hr hr' hT m]
  have E2 (x:ℝ) : ‖wave a m T (point x r)‖≤(C*Real.exp (-r*T))*major m (Real.pi/2) x := by
    unfold wave
    rw [norm_mul,Complex.norm_exp]
    have E : (I*(T:ℂ)*point x r).re= -T*r := by simp [Complex.mul_re,Complex.mul_im]
    rw [E]
    have J := H (point x r) (by simpa [abs_of_pos hr])
    rw [at_re] at J
    exact (mul_le_mul_of_nonneg_left J (Real.exp_pos _).le).trans_eq (by rw [show -T*r= -r*T by ring];ring)
  calc
    _ ≤ (∫ x:ℝ,(C*Real.exp (-r*T))*major m (Real.pi/2) x) :=
      norm_integral_le_of_norm_le ((major_integrable m (Real.pi/2) (by positivity)).const_mul _) (ae_of_all _ E2)
    _ = C*JI*Real.exp (-r*T) := by rw [integral_const_mul]; dsimp [JI];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

#print axioms moment_shift
#print axioms moment_fourier_decay
end HilbertWContourMoments
