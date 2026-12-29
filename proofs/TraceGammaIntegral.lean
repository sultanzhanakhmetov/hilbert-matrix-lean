import DualHahnBetaRatio
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open MeasureTheory Set Filter Finset
open scoped Topology
namespace TraceGammaIntegral
set_option maxHeartbeats 1000000

noncomputable def frullani (p q t : ℝ) : ℝ := (Real.exp (-p*t)-Real.exp (-q*t))/t

theorem frullani_nonneg {p q t : ℝ} (hpq : p≤q) (ht : 0<t) : 0≤frullani p q t := by
  unfold frullani
  apply div_nonneg _ ht.le
  apply sub_nonneg.mpr
  apply Real.exp_le_exp.mpr
  nlinarith

theorem frullani_param {p q t : ℝ} (hpq : p≤q) (ht : 0<t) :
    frullani p q t=∫ x in Ioo p q, Real.exp (-x*t) := by
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hpq]
  have E (x : ℝ) : -x*t=x*(-t) := by ring
  simp_rw [E]
  rw [intervalIntegral.integral_comp_mul_right Real.exp (neg_ne_zero.mpr ht.ne'),integral_exp]
  unfold frullani
  simp only [smul_eq_mul]
  rw [show q*(-t)=-q*t by ring,show p*(-t)=-p*t by ring]
  field_simp [ht.ne']
  <;> ring

theorem frullani_bound {p q t : ℝ} (hpq : p≤q) (ht : 0<t) :
    frullani p q t≤(q-p)*Real.exp (-p*t) := by
  rw [frullani_param hpq ht]
  have HI : IntegrableOn (fun x : ℝ => Real.exp (-x*t)) (Ioo p q) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hpq]
    exact (by fun_prop : Continuous (fun x : ℝ => Real.exp (-x*t))).intervalIntegrable p q
  have Hconst : IntegrableOn (fun _ : ℝ => Real.exp (-p*t)) (Ioo p q) := integrableOn_const (by simp)
  have H := setIntegral_mono_on HI Hconst measurableSet_Ioo (fun x hx => by
    apply Real.exp_le_exp.mpr
    nlinarith [hx.1,ht])
  rw [setIntegral_const,Real.volume_real_Ioo_of_le hpq,smul_eq_mul] at H
  exact H

theorem frullani_integrable {p q : ℝ} (hp : 0<p) (hpq : p≤q) :
    IntegrableOn (frullani p q) (Ioi (0:ℝ)) := by
  have HM := (integrableOn_exp_mul_Ioi (show -p<0 by linarith) 0).const_mul (q-p)
  apply Integrable.mono' HM
  · unfold frullani
    exact (by fun_prop : Measurable (fun t : ℝ => (Real.exp (-p*t)-Real.exp (-q*t))/t)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs,abs_of_nonneg (frullani_nonneg hpq ht)]
    exact frullani_bound hpq ht

theorem frullani_integral {p q : ℝ} (hp : 0<p) (hpq : p≤q) :
    (∫ t in Ioi (0:ℝ), frullani p q t)=Real.log (q/p) := by
  let μ := volume.restrict (Ioo p q)
  let ν := volume.restrict (Ioi (0:ℝ))
  have hm : Integrable (fun z : ℝ×ℝ => (1:ℝ)*Real.exp (-p*z.2)) (μ.prod ν) :=
    (integrable_const (μ:=μ) (1:ℝ)).mul_prod (integrableOn_exp_mul_Ioi (show -p<0 by linarith) 0)
  have hf : Continuous (fun z : ℝ×ℝ => Real.exp (-z.1*z.2)) := by fun_prop
  have hi : Integrable (fun z : ℝ×ℝ => Real.exp (-z.1*z.2)) (μ.prod ν) := by
    apply Integrable.mono' hm hf.aestronglyMeasurable
    apply (Measure.ae_prod_iff_ae_ae (by
      apply measurableSet_le <;> fun_prop)).mpr
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with x hx
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),one_mul]
    exact Real.exp_le_exp.mpr (by have ht0 : 0<t := ht; nlinarith [mul_nonneg (sub_nonneg.mpr hx.1.le) ht0.le])
  have H := integral_integral_swap (μ:=μ) (ν:=ν) (f:=fun x t : ℝ => Real.exp (-x*t)) hi
  change (∫ x in Ioo p q, ∫ t in Ioi (0:ℝ), Real.exp (-x*t)) =
    ∫ t in Ioi (0:ℝ), ∫ x in Ioo p q, Real.exp (-x*t) at H
  have L : (∫ x in Ioo p q, ∫ t in Ioi (0:ℝ), Real.exp (-x*t)) =
      ∫ x in Ioo p q, 1/x := by
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    change (∫ t in Ioi (0:ℝ), Real.exp (-x*t))=1/x
    rw [integral_exp_mul_Ioi (show -x<0 by linarith [hx.1]) 0]
    simp
  have R : (∫ t in Ioi (0:ℝ), ∫ x in Ioo p q, Real.exp (-x*t)) =
      ∫ t in Ioi (0:ℝ), frullani p q t := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    exact (frullani_param hpq ht).symm
  rw [L,R,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hpq,
    integral_one_div_of_pos hp (hp.trans_le hpq)] at H
  exact H.symm

noncomputable def shiftTerm (s c b : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
    frullani (s+k) (c+k) t-frullani (s+b+k) (c+b+k) t

theorem shiftTerm_factor (s c b : ℝ) (k : ℕ) (t : ℝ) :
    shiftTerm s c b k t = frullani s c t*(1-Real.exp (-b*t))*(Real.exp (-t))^k := by
  unfold shiftTerm frullani
  rw [← Real.exp_nat_mul]
  have E (a : ℝ) : Real.exp (-(a+k)*t)=Real.exp (-a*t)*Real.exp ((k:ℝ)*(-t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [E s,E c,show -(s+b+(k:ℝ))*t=(-s*t)+(-b*t)+((k:ℝ)*(-t)) by ring,
    show -(c+b+(k:ℝ))*t=(-c*t)+(-b*t)+((k:ℝ)*(-t)) by ring,
    Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_add]
  ring

theorem shiftTerm_integral (s c b : ℝ) (hs : 0<s) (hsc : s≤c) (hb : 0≤b) (k : ℕ) :
    (∫ t in Ioi (0:ℝ), shiftTerm s c b k t) =
      Real.log ((c+k)/(s+k))-Real.log ((c+b+k)/(s+b+k)) := by
  unfold shiftTerm
  rw [integral_sub (frullani_integrable (by positivity : 0<s+(k:ℝ)) (by linarith))
    (frullani_integrable (by positivity : 0<s+b+(k:ℝ)) (by linarith))]
  rw [frullani_integral (by positivity : 0<s+(k:ℝ)) (by linarith),
    frullani_integral (by positivity : 0<s+b+(k:ℝ)) (by linarith)]

noncomputable def positiveKernel (s c b t : ℝ) : ℝ :=
  frullani s c t*(1-Real.exp (-b*t))/(1-Real.exp (-t))

theorem exp_shift_bound (b t : ℝ) (hb : 0≤b) (ht : 0<t) (m : ℕ) (hm : b≤m) :
    (1-Real.exp (-b*t)) ≤ (m:ℝ)*(1-Real.exp (-t)) := by
  have H0 : Real.exp (-t)∈Ioo (0:ℝ) 1 := ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by linarith)⟩
  have H := (DualHahnBetaRatio.shift_bernoulli b hb m hm
    (t:=1-Real.exp (-t)) (by constructor <;> linarith [H0.1,H0.2])).2
  rw [show 1-(1-Real.exp (-t))=Real.exp (-t) by ring,← Real.exp_mul] at H
  simpa [show -t*b= -b*t by ring] using H


noncomputable def logTerm (s c b : ℝ) (k : ℕ) : ℝ :=
  Real.log ((c+k)/(s+k))-Real.log ((c+b+k)/(s+b+k))

theorem term_nonneg (s c b : ℝ) (hsc : s≤c) (hb : 0≤b) (k : ℕ) (t : ℝ) (ht : 0<t) :
    0≤shiftTerm s c b k t := by
  rw [shiftTerm_factor]
  have H : 0≤1-Real.exp (-b*t) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith))
  exact mul_nonneg (mul_nonneg (frullani_nonneg hsc ht) H) (by positivity)

theorem shift_sum_pointwise (s c b : ℝ) {t : ℝ} (ht : 0<t) :
    HasSum (fun k => shiftTerm s c b k t) (positiveKernel s c b t) := by
  have H : Real.exp (-t)<1 := Real.exp_lt_one_iff.mpr (by linarith)
  have H' := hasSum_geometric_of_lt_one (Real.exp_nonneg (-t)) H
  have HS := H'.mul_left (frullani s c t*(1-Real.exp (-b*t)))
  unfold positiveKernel
  simp_rw [shiftTerm_factor,div_eq_mul_inv]
  exact HS

theorem shift_integral_limit (s c b : ℝ) (hs : 0<s) (hsc : s≤c) (hb : 0≤b) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n+1), logTerm s c b k) atTop
      (𝓝 (∫ t in Ioi (0:ℝ), positiveKernel s c b t)) := by
  obtain ⟨m,hm⟩ := exists_nat_ge b
  let F := fun n (t : ℝ) => ∑ k ∈ range (n+1), shiftTerm s c b k t
  have HF (n : ℕ) : IntegrableOn (F n) (Ioi (0:ℝ)) := by
    apply integrable_finset_sum
    intro k _
    exact (frullani_integrable (by positivity : 0<s+(k:ℝ)) (by linarith)).sub
      (frullani_integrable (by positivity : 0<s+b+(k:ℝ)) (by linarith))
  have HM : IntegrableOn (fun t => (m:ℝ)*frullani s c t) (Ioi (0:ℝ)) :=
    (frullani_integrable hs hsc).const_mul _
  have Hbound (n : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), ‖F n t‖≤(m:ℝ)*frullani s c t := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    have ht0 : 0<t := ht
    have Hnon : 0≤F n t := Finset.sum_nonneg (fun k _ => term_nonneg s c b hsc hb k t ht0)
    rw [Real.norm_eq_abs,abs_of_nonneg Hnon]
    have H := shift_sum_pointwise s c b ht0
    have Hle : F n t≤positiveKernel s c b t := by
      rw [← H.tsum_eq]
      exact H.summable.sum_le_tsum _ (fun k _ => term_nonneg s c b hsc hb k t ht0)
    refine Hle.trans ?_
    unfold positiveKernel
    have Hden : 0<1-Real.exp (-t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
    apply (div_le_iff₀ Hden).mpr
    have Hmul := mul_le_mul_of_nonneg_left (exp_shift_bound b t hb ht0 m hm) (frullani_nonneg hsc ht0)
    convert Hmul using 1 <;> ring
  have Hlim : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => F n t) atTop (𝓝 (positiveKernel s c b t)) := by
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioi] with t ht
    exact (shift_sum_pointwise s c b (show 0<t from ht)).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have HD := tendsto_integral_of_dominated_convergence (fun t => (m:ℝ)*frullani s c t)
    (fun n => (HF n).1) HM Hbound Hlim
  have E (n : ℕ) : (∫ t in Ioi (0:ℝ), F n t)=∑ k ∈range (n+1), logTerm s c b k := by
    unfold F
    rw [integral_finset_sum]
    · apply Finset.sum_congr rfl
      intro k _
      exact shiftTerm_integral s c b hs hsc hb k
    · intro k _
      exact (frullani_integrable (by positivity : 0<s+(k:ℝ)) (by linarith)).sub
        (frullani_integrable (by positivity : 0<s+b+(k:ℝ)) (by linarith))
  simpa only [E] using HD

theorem log_GammaSeq (x : ℝ) (hx : 0<x) (n : ℕ) (hn : 0<n) :
    Real.log (Real.GammaSeq x n)=x*Real.log (n:ℝ)+Real.log (n.factorial:ℝ)-
      ∑ k ∈range (n+1), Real.log (x+k) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  unfold Real.GammaSeq
  rw [Real.log_div (by positivity) (ne_of_gt (Finset.prod_pos (by intro i _; positivity))),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hn',
    Real.log_prod _ _ (by intro i _; positivity)]

theorem gamma_logTerm_limit (s c b : ℝ) (hs : 0<s) (hsc : s≤c) (hb : 0≤b) :
    Tendsto (fun n : ℕ => ∑ k ∈range (n+1), logTerm s c b k) atTop
      (𝓝 (Real.log (Real.Gamma (c+b)*Real.Gamma s/(Real.Gamma c*Real.Gamma (s+b))))) := by
  have hc : 0<c := hs.trans_le hsc
  have hsb : 0<s+b := by positivity
  have hcb : 0<c+b := by positivity
  have H := ((Real.GammaSeq_tendsto_Gamma (c+b)).mul (Real.GammaSeq_tendsto_Gamma s)).div
    ((Real.GammaSeq_tendsto_Gamma c).mul (Real.GammaSeq_tendsto_Gamma (s+b)))
    (ne_of_gt (mul_pos (Real.Gamma_pos_of_pos hc) (Real.Gamma_pos_of_pos hsb)))
  have HL := (Real.continuousAt_log (ne_of_gt (div_pos
    (mul_pos (Real.Gamma_pos_of_pos hcb) (Real.Gamma_pos_of_pos hs))
    (mul_pos (Real.Gamma_pos_of_pos hc) (Real.Gamma_pos_of_pos hsb))))).tendsto.comp H
  apply HL.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have HP (x : ℝ) (hx : 0<x) : 0<Real.GammaSeq x n := by
    unfold Real.GammaSeq
    exact div_pos (by positivity) (Finset.prod_pos (by intro i _; positivity))
  change Real.log (Real.GammaSeq (c+b) n*Real.GammaSeq s n/
    (Real.GammaSeq c n*Real.GammaSeq (s+b) n))=_
  rw [Real.log_div (ne_of_gt (mul_pos (HP _ hcb) (HP _ hs)))
    (ne_of_gt (mul_pos (HP _ hc) (HP _ hsb))),
    Real.log_mul (HP _ hcb).ne' (HP _ hs).ne',Real.log_mul (HP _ hc).ne' (HP _ hsb).ne',
    log_GammaSeq _ hcb n hn,log_GammaSeq _ hs n hn,log_GammaSeq _ hc n hn,log_GammaSeq _ hsb n hn]
  have E (k : ℕ) : logTerm s c b k =
      (Real.log (c+k)-Real.log (s+k))-(Real.log (c+b+k)-Real.log (s+b+k)) := by
    unfold logTerm
    rw [Real.log_div (by positivity) (by positivity),Real.log_div (by positivity) (by positivity)]
  simp_rw [E,Finset.sum_sub_distrib]
  ring

/-- Gamma quotient identity for the positive logarithmic trace kernel. -/
theorem gamma_shift_integral (s c b : ℝ) (hs : 0<s) (hsc : s≤c) (hb : 0≤b) :
    (∫ t in Ioi (0:ℝ), positiveKernel s c b t) =
      Real.log (Real.Gamma (c+b)*Real.Gamma s/(Real.Gamma c*Real.Gamma (s+b))) :=
  tendsto_nhds_unique (shift_integral_limit s c b hs hsc hb) (gamma_logTerm_limit s c b hs hsc hb)

#print axioms shift_integral_limit
#print axioms gamma_logTerm_limit
#print axioms gamma_shift_integral
#print axioms frullani_param
#print axioms frullani_integral
#print axioms shiftTerm_integral
end TraceGammaIntegral
