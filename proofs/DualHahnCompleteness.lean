import DualHahnCompletenessCore
import SignedMomentUniqueness

open MeasureTheory Set Filter
open scoped Topology
namespace DualHahnCompleteness
open DualHahnCore DualHahnOrthogonality DualHahnTail DualHahnCompletenessCore SignedMomentUniqueness

noncomputable def sym (μ : Measure ℝ) : Measure ℝ :=
  μ + Measure.map (fun x : ℝ => -x) μ

theorem integrable_sym (μ : Measure ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (h : Integrable g μ) (h' : Integrable (fun x => g (-x)) μ) :
    Integrable g (sym μ) := by
  unfold sym
  exact h.add_measure ((integrable_map_measure hg.aestronglyMeasurable (by fun_prop : AEMeasurable (fun x : ℝ => -x) μ)).mpr h')

theorem integral_sym (μ : Measure ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (h : Integrable g μ) (h' : Integrable (fun x => g (-x)) μ) :
    (∫ x, g x ∂sym μ) = (∫ x, g x ∂μ)+(∫ x, g (-x) ∂μ) := by
  unfold sym
  rw [integral_add_measure h ((integrable_map_measure hg.aestronglyMeasurable
      (by fun_prop : AEMeasurable (fun x : ℝ => -x) μ)).mpr h'),
      integral_map (by fun_prop : AEMeasurable (fun x : ℝ => -x) μ) hg.aestronglyMeasurable]

theorem finite_of_exp (μ : Measure ℝ) (s : ℝ) (hs : 0<s)
    (he : Integrable (fun x : ℝ => Real.exp (s*|x|)) μ) : IsFiniteMeasure μ := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1:ℝ)≠0)).mp
  apply Integrable.mono' he aestronglyMeasurable_const
  filter_upwards with x
  rw [norm_one]
  exact Real.one_le_exp (mul_nonneg hs.le (abs_nonneg _))

/-- Completeness in an equivalent measurable-function formulation:
any square-integrable real function orthogonal to every q_n vanishes
almost everywhere with respect to the explicit spectral measure. -/
theorem spectral_complete (α : ℝ) (ha : 1/2≤α) (f : ℝ → ℝ)
    (hf : Measurable f) (hf2 : Integrable (fun y => (f y)^2) (spectralY α))
    (hq : ∀ n, (∫ y, q α y n*f y ∂spectralY α)=0) :
    f =ᵐ[spectralY α] 0 := by
  let μ := spectralX α
  let ν := sym μ
  let u : ℝ → ℝ := fun x => f (x^2)
  have hu : Measurable u := hf.comp (by fun_prop)
  have hue (x : ℝ) : u (-x)=u x := by dsimp [u]; rw [neg_sq]
  obtain ⟨s,hs,he⟩ := exists_exponential_moment α ha
  change Integrable (fun x : ℝ => Real.exp (s*|x|)) μ at he
  letI : IsFiniteMeasure μ := finite_of_exp μ s hs he
  letI : IsFiniteMeasure ν := by unfold ν sym; infer_instance
  have hu2μ : Integrable (fun x => (u x)^2) μ := by
    unfold μ
    exact (hf2.comp_measurable (by fun_prop : Measurable (fun x : ℝ => x^2)))
  have hu2ν : Integrable (fun x => (u x)^2) ν := by
    apply integrable_sym μ _ (hu.pow_const 2) hu2μ
    simpa only [hue] using hu2μ
  have heν : Integrable (fun x : ℝ => Real.exp (s*|x|)) ν := by
    apply integrable_sym μ _ (by fun_prop) he
    simpa only [abs_neg] using he
  have hi : Integrable u ν := by
    have HB := hu2ν.add (integrable_const (1:ℝ))
    apply Integrable.mono' HB hu.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (|u x|-1),sq_abs (u x)]
  have hE : Integrable (fun x => |u x| * Real.exp ((s/2)*|x|)) ν := by
    have HB := (hu2ν.add heν).const_mul (1/2)
    apply Integrable.mono' HB (hu.abs.mul (by fun_prop)).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    have E : Real.exp (s/2*|x|)^2=Real.exp (s*|x|) := by
      rw [pow_two,← Real.exp_add]
      congr 1 <;> ring
    nlinarith [sq_nonneg (|u x|-Real.exp (s/2*|x|)),sq_abs (u x),E]
  have hmiμ (n : ℕ) : Integrable (fun x : ℝ => x^n*u x) μ := by
    have HB := ((x_even_integrable α ha n).add hu2μ).const_mul (1/2)
    apply Integrable.mono' HB ((measurable_id.pow_const n).mul hu).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    simp only [Pi.add_apply,id_eq]
    have E : |x^n|^2 = x^(2*n) := by rw [sq_abs,← pow_mul]; congr 1 <;> ring
    nlinarith [sq_nonneg (|x^n|-|u x|),sq_abs (u x),E]
  have hmiNeg (n : ℕ) : Integrable (fun x : ℝ => (-x)^n*u (-x)) μ := by
    have H := (hmiμ n).const_mul ((-1:ℝ)^n)
    convert H using 1
    funext x
    rw [hue,← neg_one_mul x,mul_pow]
    ring
  have hmi (n : ℕ) : Integrable (fun x : ℝ => x^n*u x) ν :=
    integrable_sym μ _ ((measurable_id.pow_const n).mul hu) (hmiμ n) (hmiNeg n)
  have h_even (n : ℕ) : (∫ x : ℝ, x^(2*n)*u x ∂μ)=0 := by
    have H := (monomial_orthogonal α ha f hf hf2 hq n).2
    unfold spectralY at H
    rw [integral_map (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (spectralX α))
      ((by exact (measurable_id.pow_const n).mul hf : Measurable (fun y : ℝ => y^n*f y))).aestronglyMeasurable] at H
    simpa [μ,u,pow_mul] using H
  have hm (n : ℕ) : (∫ x : ℝ, x^n*u x ∂ν)=0 := by
    rw [integral_sym μ (fun x : ℝ => x^n*u x) ((measurable_id.pow_const n).mul hu) (hmiμ n) (hmiNeg n)]
    have E : (fun x : ℝ => (-x)^n*u (-x)) = fun x => (-1:ℝ)^n*(x^n*u x) := by
      funext x
      rw [hue,← neg_one_mul x,mul_pow]
      ring
    rw [E,integral_const_mul]
    rcases Nat.even_or_odd n with H | H
    · obtain ⟨k,hk⟩ := H
      rw [show n=2*k by omega,h_even k]
      ring
    · rw [H.neg_one_pow]
      ring
  have Hzero := exp_moment_signed_zero ν u hu (s/2) (by positivity) hi hE hmi hm
  have Hzeroμ : u =ᵐ[μ] 0 := ae_mono (show μ≤ν from Measure.le_add_right le_rfl) Hzero
  apply (ae_map_iff (by fun_prop : AEMeasurable (fun x : ℝ => x^2) μ)
    (measurableSet_eq_fun hf measurable_const)).mpr
  exact Hzeroμ

#print axioms spectral_complete
end DualHahnCompleteness
