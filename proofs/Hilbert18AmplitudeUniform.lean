import HilbertCriticalLocalGeneral
import Hilbert18MovingWaveBound
open Filter Set Complex
open scoped Topology
namespace Hilbert18AmplitudeUniform
open HilbertCriticalRegularAmplitude HilbertCriticalLocalGeneral HilbertWaveDensity Hilbert18MovingWaveBound

theorem A_lipschitz_from_zero (α a0 : ℝ) (hα : 1/2<α) :
    ∃ C>0, ∀ a∈Icc 0 a0, ‖A α a-A α 0‖≤C*a := by
  obtain ⟨r,J,hr,hr1,hJ,HJ⟩:= A_local_lipschitz α hα
  have HC : ContinuousOn (fun a:ℝ=>‖A α a-A α 0‖) (Icc 0 a0) :=
    ((A_diff α hα).continuous.sub continuous_const).norm.continuousOn
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image HC
  let C:=J+max M 0/r
  have hC : 0<C := add_pos_of_pos_of_nonneg hJ (by positivity)
  refine ⟨C,hC,?_⟩
  intro a ha
  by_cases hh : a≤r
  · exact (HJ a ⟨ha.1,hh⟩).trans (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith [div_nonneg (le_max_right M 0) hr.le]) ha.1)
  · have hh' : r<a := lt_of_not_ge hh
    have HM := hM (mem_image_of_mem _ ha)
    have H : max M 0≤(max M 0/r)*a := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hr).2
      exact mul_le_mul_of_nonneg_left hh'.le (le_max_right _ _)
    exact HM.trans ((le_max_left _ _).trans (H.trans (by dsimp [C]; nlinarith [mul_nonneg hJ.le ha.1])))

theorem B_pole_decomposition (α a0 : ℝ) (hα : 1/2<α) :
    ∃ C>0, ∀ a∈Ioc 0 a0, ‖B α a-((G α/2:ℝ):ℂ)/((a:ℂ)*I)‖≤C := by
  obtain ⟨C,hC,H⟩ := A_lipschitz_from_zero α a0 hα
  refine ⟨C,hC,?_⟩
  intro a ha
  have hna : a≠0 := ha.1.ne'
  have HA := A_eq α a hna
  have H0 := A_zero α
  have Hidentity : B α a-((G α/2:ℝ):ℂ)/((a:ℂ)*I) =
      (A α a-A α 0)/(((2*a:ℝ):ℂ)*I) := by
    rw [HA,H0]
    push_cast
    field_simp [ofReal_ne_zero.mpr hna,I_ne_zero] <;> ring
  rw [Hidentity,norm_div,norm_mul,norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (by norm_num) ha.1)]
  have Hb := H a ⟨ha.1.le,ha.2⟩
  apply (div_le_iff₀ (mul_pos (by norm_num) ha.1)).2
  nlinarith [mul_nonneg hC.le ha.1.le]

theorem uniform_real_wave_bound (α a0 : ℝ) (hα : 1/2<α) :
    ∃ C>0, ∀ a∈Ioc 0 a0, ∀ L≥0, ∀ t≥0,
      |(2*B α a*exp (((a*(L+t):ℝ):ℂ)*I)).re| ≤ C*(1+min L (1/a)+t) := by
  obtain ⟨D,hD,HD⟩ := B_pole_decomposition α a0 hα
  let ν := G α/2
  let C := 2*(D+|ν|+1)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro a ha L hL t ht
  let e := exp (((a*(L+t):ℝ):ℂ)*I)
  let Z := B α a-((ν:ℂ)/((a:ℂ)*I))
  have HZ : ‖Z‖≤D := HD a ha
  have He : ‖e‖=1 := Complex.norm_exp_ofReal_mul_I _
  have hp := abs_re_pole ν a L t ha.1 hL ht
  have Hr : |(Z*e).re|≤D := (Complex.abs_re_le_norm _).trans (by rw [norm_mul,He,mul_one]; exact HZ)
  have Hsplit : (B α a*e).re=(((ν:ℂ)/((a:ℂ)*I))*e).re+(Z*e).re := by
    rw [← Complex.add_re,← add_mul]
    congr 1
    dsimp [Z]
    ring
  have H : |(B α a*e).re|≤ |ν| *(min L (1/a)+t)+D :=
    by rw [Hsplit]; exact (abs_add_le _ _).trans (add_le_add hp Hr)
  change |(2*B α a*e).re|≤_
  rw [mul_assoc]
  change |(((2:ℝ):ℂ)*(B α a*e)).re|≤_
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
  change 2*|(B α a*e).re| ≤ _
  have hmin:0≤min L (1/a) := le_min hL (div_nonneg zero_le_one ha.1.le)
  calc
    _ ≤ 2*(|ν| * (min L (1/a)+t)+D) := mul_le_mul_of_nonneg_left H (by norm_num)
    _ ≤ _ := by
      dsimp [C]
      nlinarith only [mul_nonneg hD.le hmin,mul_nonneg hD.le ht,abs_nonneg ν,hmin,ht]

#print axioms A_lipschitz_from_zero
#print axioms B_pole_decomposition
#print axioms uniform_real_wave_bound
end Hilbert18AmplitudeUniform
