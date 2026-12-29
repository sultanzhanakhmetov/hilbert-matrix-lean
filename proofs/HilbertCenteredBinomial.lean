import HilbertQGlobalBounds
import HilbertBetaModelExact

open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCenteredBinomial
open HilbertDarbouxMatching HilbertWaveFrequency HilbertPochhammer HilbertBetaModelExact
set_option maxHeartbeats 1000000

noncomputable def s (a : ℝ) : ℂ := 1/2+(a:ℂ)*I

theorem s_re (a : ℝ) : (s a).re=1/2 := by simp [s]
theorem s_conj (a : ℝ) : conj (s a)=s (-a) := by simp [s,map_ofNat]

theorem phase_norm (b a : ℝ) (n : ℕ) : ‖z b a n‖=1 := by
  unfold z phase
  rw [norm_exp]
  simp

theorem phase_neg (b a : ℝ) (n : ℕ) : z b (-a) n=conj (z b a n) := by
  unfold z phase
  rw [← exp_conj]
  congr 1
  simp

theorem phase_power (b a : ℝ) (n : ℕ) (hb : 0<b) :
    z b a n=((b+n:ℝ):ℂ)^((a:ℂ)*I) := by
  have H : 0<b+n := by positivity
  rw [cpow_pos_exp _ H]
  unfold z phase
  congr 1
  ring

theorem center_ratio_cpow (b : ℝ) (c : ℂ) :
    Tendsto (fun n : ℕ => ((b+n:ℝ):ℂ)^c/(n:ℂ)^c) atTop (𝓝 1) := by
  have H := (nat_ratio_limit (b:ℂ)).inv₀ (by simp)
  have HE : Tendsto (fun n : ℕ => ((b+n:ℝ):ℂ)/(n:ℂ)) atTop (𝓝 1) := by
    apply (show Tendsto (fun n : ℕ => ((n:ℂ)/(n+(b:ℂ)))⁻¹) atTop (𝓝 1) from by simpa using H).congr
    intro n
    push_cast
    rw [inv_div,add_comm]
  have HC : ContinuousAt (fun x : ℂ => x^c) 1 :=
    continuousAt_id.cpow continuousAt_const one_mem_slitPlane
  have HT := HC.tendsto.comp HE
  simp only [one_cpow] at HT
  apply HT.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ),eventually_ge_atTop (Nat.ceil (1-b))] with n hn hnb
  have hnR : 0<(n:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbR : 0<b+(n:ℝ) := by
    have H : 1-b≤(n:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hnb)
    linarith
  dsimp only [Function.comp_apply]
  rw [← ofReal_natCast,← ofReal_div,div_eq_mul_inv,ofReal_mul,
    mul_cpow_ofReal_nonneg hbR.le (inv_nonneg.mpr hnR.le),ofReal_inv,inv_cpow]
  · rw [div_eq_mul_inv]
  · rw [arg_ofReal_of_nonneg hnR.le]
    exact Real.pi_ne_zero.symm

theorem center_coeff_core (b a : ℝ) :
    Tendsto (fun n : ℕ => ((b+n:ℝ):ℂ)^(1-s a)*coeff (s a) n*Gamma (s a)) atTop (𝓝 1) := by
  have hs : 0<(s a).re := by rw [s_re];norm_num
  have hG := Gamma_ne_zero_of_re_pos hs
  have H := (center_ratio_cpow b (1-s a)).mul (coeff_asymptotic (s a) hs)
  have H' := H.mul_const (Gamma (s a))
  rw [one_mul,inv_mul_cancel₀ hG] at H'
  apply H'.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have Hn : (n:ℂ)^(1-s a)≠0 := cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))
  field_simp [Hn]

theorem center_weight_identity (b a : ℝ) (hb : 0<b) (n : ℕ) :
    z b a n*((b+n:ℝ):ℂ)^(1-s a)=w b n := by
  have hX : 0<b+n := by positivity
  rw [phase_power b a n hb,← cpow_add _ _ (ofReal_ne_zero.mpr hX.ne')]
  have E : (a:ℂ)*I+(1-s a)=(1/2:ℂ) := by unfold s;ring
  rw [E,w,Real.sqrt_eq_rpow,ofReal_cpow hX.le]
  norm_num

theorem centered_coeff_asymptotic (b a : ℝ) (hb : 0<b) :
    Tendsto (fun n : ℕ => w b n*coeff (s a) n*Gamma (s a)-z b a n) atTop (𝓝 0) := by
  have H := (center_coeff_core b a).sub_const 1
  simp only [sub_self] at H
  have HN := H.norm
  simp only [norm_zero] at HN
  apply squeeze_zero_norm' _ HN
  filter_upwards with n
  have E : w b n*coeff (s a) n*Gamma (s a)-z b a n=
    z b a n*(((b+n:ℝ):ℂ)^(1-s a)*coeff (s a) n*Gamma (s a)-1) := by
    rw [← center_weight_identity b a hb n]
    ring
  rw [E,norm_mul,phase_norm,one_mul]

theorem centered_residual (α a : ℝ) (hα : 0<α) (ha : 0<a) :
    ∃ B C : ℂ, Tendsto (fun n : ℕ => w (α/2) n*
      ((DualHahnCore.q α (a^2) n:ℂ)-B*Gamma (s a)*coeff (s a) n-C*Gamma (s (-a))*coeff (s (-a)) n))
      atTop (𝓝 0) := by
  obtain ⟨B,C,H⟩ := HilbertQGlobalBounds.centered_unknown_asymptotic α a hα ha
  have hb : 0<α/2 := by linarith
  have HB := (centered_coeff_asymptotic (α/2) a hb).const_mul B
  have HC := (centered_coeff_asymptotic (α/2) (-a) hb).const_mul C
  have HR := (H.sub HB).sub HC
  simp only [mul_zero,sub_zero] at HR
  refine ⟨B,C,?_⟩
  apply HR.congr
  intro n
  rw [phase_neg]
  ring

#print axioms center_ratio_cpow
#print axioms center_coeff_core
#print axioms center_weight_identity
#print axioms centered_coeff_asymptotic
#print axioms centered_residual
end HilbertCenteredBinomial
