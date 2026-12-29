import ProjectedHilbertFactor

open MeasureTheory Set Filter Finset Matrix
open scoped BigOperators
namespace ProjectedTailEquation
open DualHahnCore DualHahnOrthogonality ProjectedGramFactor ProjectedHilbertFactor PositiveHilbertFactor

noncomputable def polyB (α : ℝ) {n : ℕ} (p : Fin n → ℝ) (y : ℝ) : ℝ :=
  ∑ i, p i*basis α y i

theorem polyB_continuous (α : ℝ) {n : ℕ} (p : Fin n → ℝ) : Continuous (polyB α p) := by
  unfold polyB
  exact continuous_finset_sum _ (fun i _ => continuous_const.mul (basis_continuous α i))

theorem polyB_sq_integrable (α : ℝ) (ha : 1/2≤α) {n : ℕ} (p : Fin n → ℝ) :
    Integrable (fun y => (polyB α p y)^2) (spectralY α) := by
  have E : (fun y => (polyB α p y)^2) = fun y =>
      ∑ i, ∑ j, (p i*p j)*(basis α y i*basis α y j) := by
    funext y
    unfold polyB
    rw [pow_two]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (spectral_basis_product_integrable α ha i j).const_mul _))

theorem sq_product_integrable (μ : Measure ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun y => (f y)^2) μ) (hg2 : Integrable (fun y => (g y)^2) μ) :
    Integrable (fun y => f y*g y) μ := by
  have H := (hf2.add hg2).const_mul (1/2)
  apply Integrable.mono' H (hf.mul hg).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|f y|-|g y|),sq_abs (f y),sq_abs (g y)]

theorem sq_sub_integrable (μ : Measure ℝ) (f g : ℝ → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf2 : Integrable (fun y => (f y)^2) μ) (hg2 : Integrable (fun y => (g y)^2) μ) :
    Integrable (fun y => (f y-g y)^2) μ := by
  have H := (hf2.add hg2).const_mul 2
  apply Integrable.mono' H ((hf.sub hg).pow_const 2).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (f y+g y)]

theorem bounded_mul_integrable (μ : Measure ℝ) (f g : ℝ → ℝ)
    (hf : Integrable f μ) (hg : Measurable g) (M : ℝ) (hM : ∀ y, |g y|≤M) :
    Integrable (fun y => f y*g y) μ := by
  apply Integrable.mono' (hf.abs.const_mul M) (hf.aestronglyMeasurable.mul hg.aestronglyMeasurable)
  filter_upwards with y
  rw [Real.norm_eq_abs]
  change |f y*g y| ≤ M*|f y|
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)).trans_eq (by ring)

theorem h_sq_mul (α a : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hf2 : Integrable (fun y => (f y)^2) (spectralY α)) :
    Integrable (fun y => (hY a y*f y)^2) (spectralY α) := by
  obtain ⟨l,u,hl,H⟩ := hY_bounds a
  have hu : 0≤u := hl.le.trans ((H 0).1.trans (H 0).2)
  have HI := bounded_mul_integrable (spectralY α) (fun y => (f y)^2) (fun y => (hY a y)^2)
    hf2 ((hY_continuous a).measurable.pow_const 2) (u^2) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hl.le.trans (H y).1) (H y).2 2)
  simpa [mul_pow,mul_comm] using HI

noncomputable def mY (a y : ℝ) : ℝ := (hY a y)⁻¹

theorem mY_continuous (a : ℝ) : Continuous (mY a) := by
  unfold mY
  exact (hY_continuous a).inv₀ (fun y => (hX_pos a _).ne')

theorem mY_bounds (a : ℝ) : ∃ l u : ℝ, 0<l ∧ ∀ y, l≤mY a y ∧ mY a y≤u := by
  obtain ⟨l,u,hl,H⟩ := hY_bounds a
  have hu : 0<u := hl.trans_le ((H 0).1.trans (H 0).2)
  refine ⟨u⁻¹,l⁻¹,inv_pos.mpr hu,?_⟩
  intro y
  exact ⟨inv_le_inv₀ hu (hl.trans_le (H y).1) |>.mpr (H y).2,
    inv_le_inv₀ (hl.trans_le (H y).1) hl |>.mpr (H y).1⟩

/-- Right-hand side of the weighted projection Gram system for arbitrary
square-integrable s, not just the inverse multiplier E. -/
noncomputable def sVec (α a : ℝ) (n : ℕ) (s : ℝ → ℝ) : Fin n → ℝ :=
  fun i => ∫ y, basis α y i*hY a y*s y ∂spectralY α

noncomputable def weightedCoeffs (α a : ℝ) (n : ℕ) (s : ℝ → ℝ) : Fin n → ℝ :=
  (Hgram (spectralY α) α (hY a) n)⁻¹ *ᵥ sVec α a n s

theorem weighted_solves (α a : ℝ) (ha : 1/2≤α) (n : ℕ) (s : ℝ → ℝ) :
    Hgram (spectralY α) α (hY a) n *ᵥ weightedCoeffs α a n s=sVec α a n s := by
  have H := (Qgram_positive α a ha n).det_pos
  rw [GramBasisChange.Qgram_det _ _ _ _ (fun i j => h_basis_product_integrable α a ha i j)] at H
  unfold weightedCoeffs
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr H.ne'),Matrix.one_mulVec]

noncomputable def tailSolve (α a : ℝ) (n : ℕ) (s : ℝ → ℝ) : ℝ → ℝ :=
  fun y => hY a y*(s y-polyB α (weightedCoeffs α a n s) y)

/-- Orthogonal-complement form of the tail equation. The first condition
means u ∈ QL²; the second means m u−s lies in PL². Thus this is exactly
Q m Q u=Q s. It is independent of the choice of representative of Q s. -/
def IsTailSolution (α a : ℝ) (n : ℕ) (s u : ℝ → ℝ) : Prop :=
    (∀ i : Fin n, (∫ y, basis α y i*u y ∂spectralY α)=0) ∧
    ∃ p : Fin n → ℝ, (fun y => mY a y*u y-s y) =ᵐ[spectralY α] polyB α p

theorem weighted_orthogonal (α a : ℝ) (ha : 1/2≤α) (n : ℕ) (s : ℝ → ℝ)
    (hs : Measurable s) (hs2 : Integrable (fun y => (s y)^2) (spectralY α))
    (i : Fin n) :
    (∫ y, basis α y i*(tailSolve α a n s y) ∂spectralY α)=0 := by
  let p := weightedCoeffs α a n s
  have hB2 : Integrable (fun y => (basis α y i)^2) (spectralY α) := by
    simpa [pow_two] using spectral_basis_product_integrable α ha i i
  have Hs := sq_product_integrable (spectralY α) (fun y => basis α y i) s (basis_continuous α i).measurable hs hB2 hs2
  obtain ⟨l,u,hl,Hbound⟩ := hY_bounds a
  have hBhs : Integrable (fun y => basis α y i*hY a y*s y) (spectralY α) := by
    convert bounded_mul_integrable (spectralY α) _ (hY a) Hs (hY_continuous a).measurable u
      (fun y => by rw [abs_of_nonneg (hl.le.trans (Hbound y).1)]; exact (Hbound y).2) using 1
    funext y; ring
  have HE : (fun y => basis α y i*tailSolve α a n s y) = fun y =>
      basis α y i*hY a y*s y -
        ∑ j : Fin n, p j*(basis α y i*basis α y j*hY a y) := by
    funext y
    unfold tailSolve polyB
    rw [mul_sub,mul_sub,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro j hj
      change _ = (weightedCoeffs α a n s j)*_
      ring
  have hSum : Integrable (fun y => ∑ j : Fin n, p j*(basis α y i*basis α y j*hY a y)) (spectralY α) :=
    integrable_finset_sum _ (fun j _ => (h_basis_product_integrable α a ha i j).const_mul _)
  rw [HE,integral_sub hBhs hSum,integral_finset_sum]
  swap
  · intro j hj
    exact (h_basis_product_integrable α a ha i j).const_mul _
  simp_rw [integral_const_mul]
  have H := congrFun (weighted_solves α a ha n s) i
  simp only [Matrix.mulVec,dotProduct,Hgram,sVec] at H
  rw [show (∑ j : Fin n, p j*(∫ y, basis α y i*basis α y j*hY a y ∂spectralY α)) =
      ∑ j : Fin n, (∫ y, basis α y i*basis α y j*hY a y ∂spectralY α)*weightedCoeffs α a n s j by
        apply Finset.sum_congr rfl; intro j hj; dsimp [p]; ring,H]
  ring

theorem tailSolve_is_solution (α a : ℝ) (ha : 1/2≤α) (n : ℕ) (s : ℝ → ℝ)
    (hs : Measurable s) (hs2 : Integrable (fun y => (s y)^2) (spectralY α)) :
    IsTailSolution α a n s (tailSolve α a n s) ∧
    Measurable (tailSolve α a n s) ∧ Integrable (fun y => (tailSolve α a n s y)^2) (spectralY α) := by
  have hp := polyB_continuous α (weightedCoeffs α a n s)
  have hh := hY_continuous a
  refine ⟨⟨weighted_orthogonal α a ha n s hs hs2,?_⟩,hh.measurable.mul (hs.sub hp.measurable),?_⟩
  · refine ⟨fun i => -weightedCoeffs α a n s i,?_⟩
    filter_upwards with y
    dsimp [mY,tailSolve]
    have hh' : hY a y≠0 := (hX_pos a _).ne'
    rw [← mul_assoc,inv_mul_cancel₀ hh',one_mul]
    unfold polyB
    simp [neg_mul,Finset.sum_neg_distrib]
  · exact h_sq_mul α a _ (hs.sub hp.measurable)
      (sq_sub_integrable _ _ _ hs hp.measurable hs2 (polyB_sq_integrable α ha _))

theorem tail_solution_unique (α a : ℝ) (ha : 1/2≤α) (n : ℕ) (s u v : ℝ → ℝ)
    (hu : Measurable u) (hv : Measurable v)
    (hu2 : Integrable (fun y => (u y)^2) (spectralY α))
    (hv2 : Integrable (fun y => (v y)^2) (spectralY α))
    (hU : IsTailSolution α a n s u) (hV : IsTailSolution α a n s v) :
    u =ᵐ[spectralY α] v := by
  let w := fun y => u y-v y
  have hw : Measurable w := hu.sub hv
  have hw2 := sq_sub_integrable (spectralY α) u v hu hv hu2 hv2
  have Hmom (i : Fin n) : Integrable (fun y => basis α y i*w y) (spectralY α) ∧
      (∫ y, basis α y i*w y ∂spectralY α)=0 := by
    have hB2 : Integrable (fun y => (basis α y i)^2) (spectralY α) := by
      simpa [pow_two] using spectral_basis_product_integrable α ha i i
    have Hu := sq_product_integrable _ _ _ (basis_continuous α i).measurable hu hB2 hu2
    have Hv := sq_product_integrable _ _ _ (basis_continuous α i).measurable hv hB2 hv2
    simp only [w,mul_sub]
    exact ⟨Hu.sub Hv,by rw [integral_sub Hu Hv,hU.1 i,hV.1 i,sub_zero]⟩
  obtain ⟨p,hp⟩ := hU.2
  obtain ⟨q,hq⟩ := hV.2
  have Hpoly : (fun y => mY a y*w y) =ᵐ[spectralY α] polyB α (p-q) := by
    filter_upwards [hp,hq] with y hy1 hy2
    simp only [polyB,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] at hy1 hy2 ⊢
    dsimp [w]
    nlinarith
  obtain ⟨l,M,hl,Hm⟩ := mY_bounds a
  have Hmi : Integrable (fun y => (w y)^2*mY a y) (spectralY α) :=
    bounded_mul_integrable _ _ _ hw2 (mY_continuous a).measurable M
      (fun y => by rw [abs_of_nonneg (hl.le.trans (Hm y).1)]; exact (Hm y).2)
  have Hzero : (∫ y, (w y)^2*mY a y ∂spectralY α)=0 := by
    have HE : (fun y => (w y)^2*mY a y) =ᵐ[spectralY α]
        fun y => ∑ i : Fin n, (p i-q i)*(basis α y i*w y) := by
      filter_upwards [Hpoly] with y hy
      have H : (w y)^2*mY a y = w y*(mY a y*w y) := by ring
      rw [H,hy]
      unfold polyB
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Pi.sub_apply]
      ring
    rw [integral_congr_ae HE,integral_finset_sum _ (fun i _ => (Hmom i).1.const_mul _)]
    simp_rw [integral_const_mul,(fun i => (Hmom i).2),mul_zero,Finset.sum_const_zero]
  have Hnonneg : 0 ≤ᵐ[spectralY α] fun y => (w y)^2*mY a y :=
    ae_of_all _ (fun y => mul_nonneg (sq_nonneg _) (hl.le.trans (Hm y).1))
  have Hae := (integral_eq_zero_iff_of_nonneg_ae Hnonneg Hmi).mp Hzero
  filter_upwards [Hae] with y hy
  change (w y)^2*mY a y=0 at hy
  have Hne : mY a y≠0 := (hl.trans_le (Hm y).1).ne'
  have H := (mul_eq_zero.mp hy).resolve_right Hne
  have Hw : w y=0 := by nlinarith
  exact sub_eq_zero.mp Hw

theorem E_sq_integrable (α : ℝ) (ha : 1/2≤α) :
    Integrable (fun y => (E y)^2) (spectralY α) := by
  have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (spectralY α) := by
    simpa [basis] using (spectral_basis α ha 0).1
  letI : IsFiniteMeasure (spectralY α) := (integrable_const_iff_isFiniteMeasure one_ne_zero).mp h1
  apply Integrable.mono' (integrable_const (16:ℝ))
    ((by unfold E; fun_prop : Measurable (fun y : ℝ => (E y)^2))).aestronglyMeasurable
  filter_upwards [spectral_nonneg α] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  have Hb : 0≤E y ∧ E y≤4 := by
    unfold E
    exact ⟨by positivity,(div_le_iff₀ (by positivity : 0<y+1/4)).mpr (by linarith)⟩
  nlinarith [mul_nonneg (show 0≤4-E y by linarith [Hb.2]) (show 0≤4+E y by linarith [Hb.1])]

theorem E_measurable : Measurable E := by unfold E; fun_prop

/-- The second identity of Lemma 2.1 in its equivalent tail-equation
form: the actual weighted residual is the unique solution to compressed
multiplication by 1/h with the projected inverse-multiplier input E.
The basis B spans exactly the polynomials of degree <n. -/
theorem weighted_residual_tail (α a : ℝ) (ha : 1/2≤α) (n : ℕ) :
    let r : ℝ → ℝ := fun y => E y-polyB α (projectionCoeffs α a n) y
    let u : ℝ → ℝ := fun y => hY a y*r y
    IsTailSolution α a n E u ∧ Measurable u ∧
    Integrable (fun y => (u y)^2) (spectralY α) ∧
    ∀ v : ℝ → ℝ, Measurable v → Integrable (fun y => (v y)^2) (spectralY α) →
      IsTailSolution α a n E v → v =ᵐ[spectralY α] u := by
  have HE : weightedCoeffs α a n E = projectionCoeffs α a n := rfl
  obtain ⟨Hsol,Hmeas,Hint⟩ := tailSolve_is_solution α a ha n E E_measurable (E_sq_integrable α ha)
  change IsTailSolution α a n E (fun y => hY a y*(E y-polyB α (projectionCoeffs α a n) y)) ∧ _
  rw [← HE]
  change IsTailSolution α a n E (tailSolve α a n E) ∧ _
  exact ⟨Hsol,Hmeas,Hint,fun v hv hv2 hsol => tail_solution_unique α a ha n E v _ hv Hmeas hv2 Hint hsol Hsol⟩

#print axioms tail_solution_unique
#print axioms weighted_residual_tail

#print axioms weighted_orthogonal
#print axioms tailSolve_is_solution
end ProjectedTailEquation
