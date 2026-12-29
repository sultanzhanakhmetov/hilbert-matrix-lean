import ProjectedTailEquation

open MeasureTheory Set Filter Finset Matrix
open scoped BigOperators
namespace ProjectedTailCompression
open DualHahnCore DualHahnOrthogonality GramBasisChange ProjectedGramFactor ProjectedHilbertFactor ProjectedTailEquation PositiveHilbertFactor

noncomputable def polyQ (α : ℝ) {n : ℕ} (p : Fin n → ℝ) (y : ℝ) : ℝ :=
  ∑ i, p i*q α y i

theorem polyQ_eq_polyB (α y : ℝ) {n : ℕ} (p : Fin n → ℝ) :
    polyQ α p y=polyB α (A n *ᵥ p) y := by
  unfold polyQ polyB Matrix.mulVec dotProduct
  simp_rw [q_sum α y n,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem polyB_eq_polyQ (α : ℝ) {n : ℕ} (p : Fin n → ℝ) :
    polyB α p=polyQ α ((A n)⁻¹ *ᵥ p) := by
  have hA : (A n).det≠0 := by
    intro h
    have H := A_det_sq n
    rw [h,mul_zero] at H
    norm_num at H
  funext y
  rw [polyQ_eq_polyB,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA),Matrix.one_mulVec]

noncomputable def Pn (α : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  polyQ α (fun i : Fin n => ∫ y, q α y i*f y ∂spectralY α)

noncomputable def Qn (α : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun y => f y-Pn α n f y

theorem q_inner_polyQ (α : ℝ) (ha : 1/2≤α) {n : ℕ} (p : Fin n → ℝ) (i : Fin n) :
    (∫ y, q α y i*polyQ α p y ∂spectralY α)=p i := by
  have E : (fun y => q α y i*polyQ α p y)=fun y => ∑ j : Fin n, p j*(q α y i*q α y j) := by
    funext y
    unfold polyQ
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E,integral_finset_sum]
  · simp_rw [integral_const_mul]
    have H (j : Fin n) : (∫ y, q α y i*q α y j ∂spectralY α) = if i=j then 1 else 0 := by
      rw [spectral_integral α ha _ ((q_continuous α i).mul (q_continuous α j)),orthogonality α ha]
      simp [DualHahnGram.delta,Fin.val_inj]
    simp_rw [H]
    simp
  · intro j hj
    exact (spectral_q_product_integrable α ha i j).const_mul _

theorem Qn_polyB (α : ℝ) (ha : 1/2≤α) {n : ℕ} (p : Fin n → ℝ) :
    Qn α n (polyB α p)=0 := by
  rw [polyB_eq_polyQ α p]
  unfold Qn Pn
  simp_rw [q_inner_polyQ α ha]
  funext y
  simp

theorem Qn_congr (α : ℝ) (n : ℕ) {f g : ℝ → ℝ}
    (H : f =ᵐ[spectralY α] g) : Qn α n f =ᵐ[spectralY α] Qn α n g := by
  have HP : Pn α n f = Pn α n g := by
    unfold Pn
    congr 1
    funext i
    apply integral_congr_ae
    filter_upwards [H] with y hy
    rw [hy]
  filter_upwards [H] with y hy
  simp [Qn,hy,HP]

theorem q_product_sq_integrable (α : ℝ) (ha : 1/2≤α) (f : ℝ → ℝ)
    (hf : Measurable f) (hf2 : Integrable (fun y => (f y)^2) (spectralY α)) (i : ℕ) :
    Integrable (fun y => q α y i*f y) (spectralY α) := by
  have H : Integrable (fun y => (q α y i)^2) (spectralY α) := by
    simpa [pow_two] using spectral_q_product_integrable α ha i i
  exact sq_product_integrable _ _ _ (q_continuous α i).measurable hf H hf2

theorem Qn_sub (α : ℝ) (ha : 1/2≤α) (n : ℕ) (f g : ℝ → ℝ)
    (hf : Measurable f) (hg : Measurable g) (hf2 : Integrable (fun y => (f y)^2) (spectralY α))
    (hg2 : Integrable (fun y => (g y)^2) (spectralY α)) :
    Qn α n (fun y => f y-g y)=fun y => Qn α n f y-Qn α n g y := by
  have H (i : Fin n) : (∫ y, q α y i*(f y-g y) ∂spectralY α) =
      (∫ y, q α y i*f y ∂spectralY α)-(∫ y, q α y i*g y ∂spectralY α) := by
    simp_rw [mul_sub]
    exact integral_sub (q_product_sq_integrable α ha f hf hf2 i) (q_product_sq_integrable α ha g hg hg2 i)
  funext y
  unfold Qn Pn polyQ
  simp_rw [H,sub_mul,Finset.sum_sub_distrib]
  ring

theorem m_sq_mul (α a : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hf2 : Integrable (fun y => (f y)^2) (spectralY α)) :
    Integrable (fun y => (mY a y*f y)^2) (spectralY α) := by
  obtain ⟨l,u,hl,H⟩ := mY_bounds a
  have hu : 0≤u := hl.le.trans ((H 0).1.trans (H 0).2)
  have HI := bounded_mul_integrable (spectralY α) (fun y => (f y)^2) (fun y => (mY a y)^2)
    hf2 ((mY_continuous a).measurable.pow_const 2) (u^2) (fun y => by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hl.le.trans (H y).1) (H y).2 2)
  simpa [mul_pow,mul_comm] using HI

theorem Qn_tail_solution (α a : ℝ) (ha : 1/2≤α) (n : ℕ) (s u : ℝ → ℝ)
    (hs : Measurable s) (hu : Measurable u)
    (hs2 : Integrable (fun y => (s y)^2) (spectralY α))
    (hu2 : Integrable (fun y => (u y)^2) (spectralY α))
    (hsol : IsTailSolution α a n s u) :
    Qn α n u=u ∧ (Qn α n (fun y => mY a y*Qn α n u y)) =ᵐ[spectralY α] Qn α n s := by
  have Hq (i : Fin n) : (∫ y, q α y i*u y ∂spectralY α)=0 := by
    simp_rw [q_sum α _ n i,Finset.sum_mul]
    have E : (fun y => ∑ k : Fin n, A n k i*basis α y k*u y) =
        fun y => ∑ k : Fin n, A n k i*(basis α y k*u y) := by
      funext y; apply Finset.sum_congr rfl; intro k hk; ring
    rw [E,integral_finset_sum]
    · simp_rw [integral_const_mul,(fun k => hsol.1 k),mul_zero,Finset.sum_const_zero]
    · intro k hk
      have hB2 : Integrable (fun y => (basis α y k)^2) (spectralY α) := by
        simpa [pow_two] using spectral_basis_product_integrable α ha k k
      exact (sq_product_integrable _ _ _ (basis_continuous α k).measurable hu hB2 hu2).const_mul _
  have HE : Qn α n u=u := by
    unfold Qn Pn polyQ
    simp_rw [Hq,zero_mul,Finset.sum_const_zero,sub_zero]
  refine ⟨HE,?_⟩
  rw [HE]
  obtain ⟨p,hp⟩ := hsol.2
  have H := Qn_congr α n hp
  rw [Qn_polyB α ha p,Qn_sub α ha n _ _ ((mY_continuous a).measurable.mul hu) hs
      (m_sq_mul α a u hu hu2) hs2] at H
  filter_upwards [H] with y hy
  exact sub_eq_zero.mp hy

/-- For every square-integrable source, compression to the polynomial
orthogonal complement is solved by the weighted projection formula. -/
theorem explicit_tail_compression_solve (α a : ℝ) (ha : 1/2≤α) (n : ℕ) (s : ℝ → ℝ)
    (hs : Measurable s) (hs2 : Integrable (fun y => (s y)^2) (spectralY α)) :
    Qn α n (tailSolve α a n s)=tailSolve α a n s ∧
      Qn α n (fun y => mY a y*Qn α n (tailSolve α a n s) y) =ᵐ[spectralY α] Qn α n s := by
  obtain ⟨hsol,hm,hi⟩ := tailSolve_is_solution α a ha n s hs hs2
  exact Qn_tail_solution α a ha n s _ hs hm hs2 hi hsol

theorem lemma21_second (α a : ℝ) (ha : 1/2≤α) (n : ℕ) :
    let r : ℝ → ℝ := fun y => E y-polyB α (projectionCoeffs α a n) y
    let u : ℝ → ℝ := fun y => hY a y*r y
    Qn α n u=u ∧ Qn α n (fun y => mY a y*Qn α n u y) =ᵐ[spectralY α] Qn α n E := by
  have HE : weightedCoeffs α a n E=projectionCoeffs α a n := rfl
  simpa [tailSolve,HE] using explicit_tail_compression_solve α a ha n E E_measurable (E_sq_integrable α ha)

#print axioms Qn_polyB
#print axioms Qn_sub
#print axioms explicit_tail_compression_solve
#print axioms lemma21_second
end ProjectedTailCompression
