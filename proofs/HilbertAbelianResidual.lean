import HilbertCenteredBinomial
import HilbertEulerHypergeom
open Filter Set Complex Finset
open scoped Topology
namespace HilbertAbelianResidual
open HilbertCenteredBinomial HilbertDarbouxMatching HilbertPochhammer HilbertBinomialPower
set_option maxHeartbeats 1000000

noncomputable def c (n : ℕ) : ℝ := ‖coeff (s 0) n‖

theorem coeff_zero_imag (n : ℕ) : coeff (s 0) n=(c n:ℂ) := by
  have E : s 0=((1/2:ℝ):ℂ) := by simp [s]
  let R : ℝ := (∏ j∈range n,((1/2:ℝ)+(j:ℝ)))/(n.factorial:ℝ)
  have hR : 0<R := by dsimp [R]; positivity
  have ER : coeff (s 0) n=(R:ℂ) := by
    rw [E,coeff,rising_real]
    unfold R
    rw [ofReal_div,ofReal_natCast]
  rw [c,ER,norm_real,Real.norm_eq_abs,abs_of_pos hR]

theorem c_nonneg (n : ℕ) : 0≤c n := norm_nonneg _

theorem c_hasSum (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    HasSum (fun n : ℕ => c n*(1-ε)^n) (Real.sqrt ε)⁻¹ := by
  have hz : ‖((1-ε:ℝ):ℂ)‖<1 := by rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-ε)];linarith
  have H := powF_hasSum (s 0) ((1-ε:ℝ):ℂ) (by rw [s_re];norm_num) hz
  have E : powF (s 0) ((1-ε:ℝ):ℂ)=((Real.sqrt ε)⁻¹:ℂ) := by
    unfold powF s
    push_cast
    rw [sub_sub_cancel]
    simp only [ofReal_zero,zero_mul,add_zero]
    rw [show -(1/2:ℂ)=((-(1/2):ℝ):ℂ) by push_cast;ring,← ofReal_cpow he.le,Real.rpow_neg he.le,← Real.sqrt_eq_rpow,ofReal_inv]
  rw [E] at H
  have HH := reCLM.hasSum H
  simp_rw [coeff_zero_imag,← ofReal_pow,← ofReal_mul,← ofReal_inv] at HH
  exact HH

theorem centered_lower (b : ℝ) (hb : 0<b) :
    ∀ᶠ n : ℕ in atTop, 1/2≤‖w b n‖*c n*‖Gamma (s 0)‖ := by
  have H := centered_coeff_asymptotic b 0 hb
  have E (n : ℕ) : z b 0 n=1 := by simp [z,HilbertWaveFrequency.phase]
  simp_rw [E] at H
  have H' := H.add_const 1
  simp only [sub_add_cancel,zero_add] at H'
  have HN := H'.norm
  simp only [norm_one,norm_mul] at HN
  filter_upwards [(tendsto_order.mp HN).1 (1/2) (by norm_num)] with n hn
  exact hn.le

theorem eventually_relative (b : ℝ) (hb : 0<b) (a : ℕ→ℂ)
    (ha : Tendsto (fun n => w b n*a n) atTop (𝓝 0)) (η : ℝ) (hη : 0<η) :
    ∀ᶠ n : ℕ in atTop, ‖a n‖≤η*c n := by
  have hG : 0<‖Gamma (s 0)‖ := norm_pos_iff.mpr (Gamma_ne_zero_of_re_pos (by rw [s_re];norm_num))
  have HN := ha.norm
  simp only [norm_zero,norm_mul] at HN
  filter_upwards [centered_lower b hb,(tendsto_order.mp HN).2 (η/(2*‖Gamma (s 0)‖)) (by positivity)] with n h1 h2
  have hw : 0<‖w b n‖ := by unfold w; rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_pos.2 (by positivity)
  apply (mul_le_mul_iff_of_pos_left hw).1
  have H := (lt_div_iff₀ (show 0<2*‖Gamma (s 0)‖ by positivity)).1 h2
  have H' := mul_le_mul_of_nonneg_right h1 (show 0≤2*η by positivity)
  apply (mul_le_mul_iff_of_pos_right (show 0<2*‖Gamma (s 0)‖ by positivity)).1
  nlinarith

theorem abel_residual_summable (a : ℕ→ℂ)
    (ha : ∀ η>0, ∀ᶠ n in atTop, ‖a n‖≤η*c n) (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    Summable (fun n : ℕ => ‖a n*((1-ε:ℝ):ℂ)^n‖) := by
  apply (c_hasSum ε he he1).summable.of_norm_bounded_eventually_nat
  filter_upwards [ha 1 zero_lt_one] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-ε)]
  exact mul_le_mul_of_nonneg_right (by simpa using hn) (pow_nonneg (by linarith : 0≤1-ε) _)

theorem abel_estimate (a : ℕ→ℂ)
    (ha : ∀ η>0, ∀ᶠ n in atTop, ‖a n‖≤η*c n) :
    Tendsto (fun ε : ℝ => (Real.sqrt ε:ℂ)*(∑' n : ℕ, a n*((1-ε:ℝ):ℂ)^n))
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨N,hN⟩ := eventually_atTop.1 (ha (δ/2) (by positivity))
  let M := ∑ n∈range N,‖a n‖
  have hM : 0≤M := Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  have HS : Tendsto (fun ε : ℝ => Real.sqrt ε*M) (𝓝[>] 0) (𝓝 0) := by
    have H := Real.continuous_sqrt.continuousAt (x:=0)
    simpa using (H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))).mul_const M
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),
    (tendsto_order.mp HS).2 (δ/2) (by positivity)] with ε he he1 hsmall
  have he' : 0<ε := he
  have he1' : ε<1 := he1
  have hr : 0<1-ε := by linarith
  have hr1 : 1-ε≤1 := by linarith [show 0<ε from he]
  have hroot : 0<Real.sqrt ε := Real.sqrt_pos.2 he
  let f := fun n : ℕ => ‖a n*((1-ε:ℝ):ℂ)^n‖
  have hf : Summable f := abel_residual_summable a ha ε he he1
  have hfs : Summable (fun n : ℕ => a n*((1-ε:ℝ):ℂ)^n) := hf.of_norm
  have hC := c_hasSum ε he he1
  have hprefix : ∑ n∈range N,f n≤M := by
    unfold M
    apply sum_le_sum
    intro n hn
    dsimp [f]
    rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr.le hr1)
  have htail : (∑' n : ℕ,f (n+N))≤(δ/2)*(Real.sqrt ε)⁻¹ := by
    have Hshift : Summable (fun n : ℕ => c (n+N)*(1-ε)^(n+N)) :=
      (summable_nat_add_iff N).2 hC.summable
    calc
      _ ≤ ∑' n : ℕ,(δ/2)*(c (n+N)*(1-ε)^(n+N)) := by
        apply ((summable_nat_add_iff N).2 hf).tsum_le_tsum _ (Hshift.mul_left _)
        intro n
        dsimp [f]
        rw [norm_mul,norm_pow,norm_real,Real.norm_eq_abs,abs_of_pos hr,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hN _ (by omega)) (by positivity)
      _ = (δ/2)*(∑' n : ℕ,c (n+N)*(1-ε)^(n+N)) := by rw [tsum_mul_left]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have HE := hC.summable.sum_add_tsum_nat_add N
        rw [hC.tsum_eq] at HE
        have HNN : 0≤∑ n∈range N,c n*(1-ε)^n := Finset.sum_nonneg (fun n _=>mul_nonneg (c_nonneg n) (by positivity))
        linarith
  have htotal := hf.sum_add_tsum_nat_add N
  have Hnorm := norm_tsum_le_tsum_norm hf
  change ‖∑' n : ℕ,a n*((1-ε:ℝ):ℂ)^n‖≤∑' n : ℕ,f n at Hnorm
  rw [← htotal] at Hnorm
  rw [dist_zero_right,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos hroot]
  have Hprod := mul_le_mul_of_nonneg_left (Hnorm.trans (add_le_add hprefix htail)) hroot.le
  rw [mul_add,← mul_assoc,mul_comm (Real.sqrt ε) (δ/2),mul_assoc,mul_inv_cancel₀ hroot.ne',mul_one] at Hprod
  linarith

theorem centered_abel_residual (b : ℝ) (hb : 0<b) (a : ℕ→ℂ)
    (ha : Tendsto (fun n => w b n*a n) atTop (𝓝 0)) :
    Tendsto (fun ε : ℝ => (Real.sqrt ε:ℂ)*(∑' n : ℕ,a n*((1-ε:ℝ):ℂ)^n))
      (𝓝[>] 0) (𝓝 0) :=
  abel_estimate a (eventually_relative b hb a ha)

#print axioms coeff_zero_imag
#print axioms c_hasSum
#print axioms centered_lower
#print axioms eventually_relative
#print axioms abel_residual_summable
#print axioms abel_estimate
#print axioms centered_abel_residual
end HilbertAbelianResidual
