import HilbertAbelianResidual
import HilbertDarbouxGeneratingLimit

open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertDarbouxUnknownLimit
open HilbertAbelianResidual HilbertCenteredBinomial HilbertDarbouxGeneratingLimit HilbertDarbouxMatching HilbertQGeneratingGlobal HilbertPochhammer HilbertBinomialPower HilbertAbelPhaseUniqueness
set_option maxHeartbeats 1000000

noncomputable def residual (α a : ℝ) (B C : ℂ) (n : ℕ) : ℂ :=
  (DualHahnCore.q α (a^2) n:ℂ)-B*Gamma (s a)*coeff (s a) n-C*Gamma (s (-a))*coeff (s (-a)) n

theorem residual_normalized_eq (α a : ℝ) (hα : 0<α) (ha : 0<a) (B C : ℂ)
    (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (Real.sqrt ε:ℂ)*(∑' n, residual α a B C n*((1-ε:ℝ):ℂ)^n)=
      normalized α a ε-(B*Gamma (s a)*p (-a) ε+C*Gamma (s (-a))*p a ε) := by
  let Z := ((1-ε:ℝ):ℂ)
  have hz : ‖Z‖<1 := by dsimp [Z];rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-ε)];linarith
  have hB := powF_hasSum (s a) Z (by rw [s_re];norm_num) hz
  have hC := powF_hasSum (s (-a)) Z (by rw [s_re];norm_num) hz
  have hQ := qseries_hassum α a hα ha Z hz
  have hBs := hB.summable.mul_left (B*Gamma (s a))
  have hCs := hC.summable.mul_left (C*Gamma (s (-a)))
  have E (n : ℕ) : residual α a B C n*Z^n=
      (DualHahnCore.q α (a^2) n:ℂ)*Z^n-
      (B*Gamma (s a))*(coeff (s a) n*Z^n)-
      (C*Gamma (s (-a)))*(coeff (s (-a)) n*Z^n) := by unfold residual;ring
  change (Real.sqrt ε:ℂ)*(∑' n, residual α a B C n*Z^n)=_
  simp_rw [E]
  rw [Summable.tsum_sub (hQ.summable.sub hBs) hCs,Summable.tsum_sub hQ.summable hBs,tsum_mul_left,tsum_mul_left,hB.tsum_eq,hC.tsum_eq]
  unfold powF
  have EZ : 1-Z=(ε:ℂ) := by dsimp [Z];push_cast;ring
  rw [EZ]
  have HB := square_root_factor (-a) ε he
  have HC := square_root_factor a ε he
  unfold v at HB HC
  rw [neg_neg] at HB
  unfold normalized
  change (Real.sqrt ε:ℂ)*((∑' n,(DualHahnCore.q α (a^2) n:ℂ)*Z^n)-
      B*Gamma (s a)*(ε:ℂ)^(-s a)-C*Gamma (s (-a))*(ε:ℂ)^(-s (-a)))=
    (Real.sqrt ε:ℂ)*(∑' n,(DualHahnCore.q α (a^2) n:ℂ)*Z^n)-
      (B*Gamma (s a)*p (-a) ε+C*Gamma (s (-a))*p a ε)
  rw [← HB,← HC]
  ring

theorem unknown_normalized_limit (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    ∃ B C : ℂ, Tendsto (fun n => w (α/2) n*residual α a B C n) atTop (𝓝 0) ∧
    Tendsto (fun ε : ℝ => normalized α a ε-
      (B*Gamma (s a)*p (-a) ε+C*Gamma (s (-a))*p a ε)) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨B,C,H⟩ := centered_residual α a hα ha
  have HR : Tendsto (fun n => w (α/2) n*residual α a B C n) atTop (𝓝 0) := H
  have Habel := centered_abel_residual (α/2) (by linarith) (residual α a B C) HR
  refine ⟨B,C,HR, Habel.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε he he1
  exact residual_normalized_eq α a hα ha B C ε he he1

theorem identify_from_expansion (α a : ℝ) (hα : 0<α) (ha : 0<a) (D E : ℂ)
    (Hknown : Tendsto (fun ε : ℝ => normalized α a ε-(D*p (-a) ε+E*p a ε)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun n => w (α/2) n*residual α a (D/Gamma (s a)) (E/Gamma (s (-a))) n) atTop (𝓝 0) := by
  obtain ⟨B,C,HR,Hunknown⟩ := unknown_normalized_limit α a hα ha
  have HH := Hknown.sub Hunknown
  simp only [sub_zero] at HH
  have Hphase : Tendsto (fun ε : ℝ =>
      (C*Gamma (s (-a))-E)*p a ε+(B*Gamma (s a)-D)*p (-a) ε) (𝓝[>] 0) (𝓝 0) := by
    apply HH.congr
    intro ε
    ring
  obtain ⟨EC,EB⟩ := phase_unique a ha _ _ Hphase
  have hG := Gamma_ne_zero_of_re_pos (s:=s a) (by rw [s_re];norm_num)
  have hG' := Gamma_ne_zero_of_re_pos (s:=s (-a)) (by rw [s_re];norm_num)
  have hB : B=D/Gamma (s a) := (eq_div_iff hG).2 (sub_eq_zero.mp EB)
  have hC : C=E/Gamma (s (-a)) := (eq_div_iff hG').2 (sub_eq_zero.mp EC)
  simpa only [hB,hC] using HR

theorem centered_from_residual (α a : ℝ) (hα : 0<α) (B C : ℂ)
    (H : Tendsto (fun n => w (α/2) n*residual α a B C n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => w (α/2) n*(DualHahnCore.q α (a^2) n:ℂ)-
      (B*z (α/2) a n+C*conj (z (α/2) a n))) atTop (𝓝 0) := by
  have hb : 0<α/2 := by linarith
  have H' := (H.add ((centered_coeff_asymptotic (α/2) a hb).const_mul B)).add
    ((centered_coeff_asymptotic (α/2) (-a) hb).const_mul C)
  simp only [mul_zero,add_zero] at H'
  apply H'.congr
  intro n
  rw [phase_neg]
  unfold residual
  ring

#print axioms residual_normalized_eq
#print axioms unknown_normalized_limit
#print axioms identify_from_expansion
#print axioms centered_from_residual
end HilbertDarbouxUnknownLimit
