import GramBasisChange
import HilbertMatrixElements
import PositiveHilbertFactor
import Mathlib.LinearAlgebra.Matrix.PosDef

open MeasureTheory Set Filter Finset Matrix
open scoped BigOperators
namespace ProjectedHilbertFactor
open DualHahnCore ProjectedGramFactor DualHahnOrthogonality HilbertMatrixElements GramBasisChange

theorem Qgram_hilbert (α β : ℝ) (ha : 1/2≤α) (n : ℕ) :
    Qgram (spectralY α) α (fun y => 1-(β/Real.pi)*κ y) n =
      1-(β/Real.pi) • HilbertOscillations.hilbert n α := by
  ext i j
  unfold Qgram
  have h1 := spectral_q_product_integrable α ha i j
  have h2 : Integrable (fun y => (β/Real.pi)*(κ y*(q α y i*q α y j))) (spectralY α) := by
    have H := (h1.abs.const_mul Real.pi)
    have H' : Integrable (fun y => κ y*(q α y i*q α y j)) (spectralY α) := by
      apply Integrable.mono' H (κ_continuous.mul ((q_continuous α i).mul (q_continuous α j))).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (κ_nonneg y)]
      exact mul_le_mul_of_nonneg_right (HilbertWilsonMass.multiplier_bound _).2 (abs_nonneg _)
    exact H'.const_mul _
  have E : (fun y => q α y i*q α y j*(1-β/Real.pi*κ y)) =
    fun y => q α y i*q α y j-(β/Real.pi)*(κ y*(q α y i*q α y j)) := by funext y; ring
  rw [E,integral_sub h1 h2,integral_const_mul]
  have H1 : (∫ y, q α y i*q α y j ∂spectralY α) = DualHahnGram.delta i j := by
    rw [spectral_integral α ha _ ((q_continuous α i).mul (q_continuous α j)),orthogonality α ha]
  have H2 : (∫ y, κ y*(q α y i*q α y j) ∂spectralY α) =
      hilbertEntry α i j := by
    rw [spectral_integral α ha _ (κ_continuous.mul ((q_continuous α i).mul (q_continuous α j)))]
    have H := matrix_elements α ha i j
    convert H using 1
    apply integral_congr_ae
    filter_upwards with x
    rw [κ_ae]
    ring
  rw [H1,H2]
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    HilbertOscillations.hilbert,hilbertEntry,DualHahnGram.delta]
  simp only [Fin.val_inj]
  ring


open PositiveHilbertFactor

theorem bounded_basis_product (α : ℝ) (ha : 1/2≤α) (h : ℝ → ℝ)
    (hh : Continuous h) (M : ℝ) (hM : ∀ y, |h y| ≤ M) (i j : ℕ) :
    Integrable (fun y => basis α y i*basis α y j*h y) (spectralY α) := by
  have H := (spectral_basis_product_integrable α ha i j).abs.const_mul M
  apply Integrable.mono' H (((basis_continuous α i).mul (basis_continuous α j)).mul hh).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul]
  calc
    _ ≤ |basis α y i*basis α y j| * M := mul_le_mul_of_nonneg_left (hM y) (abs_nonneg _)
    _ = _ := by ring

theorem h_basis_product_integrable (α a : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    Integrable (fun y => basis α y i*basis α y j*hY a y) (spectralY α) := by
  obtain ⟨l,u,hl,H⟩ := hY_bounds a
  apply bounded_basis_product α ha (hY a) (hY_continuous a) u _ i j
  intro y
  rw [abs_of_nonneg (hl.le.trans (H y).1)]
  exact (H y).2

theorem h_E_integrable (α a : ℝ) (ha : 1/2≤α) (i : ℕ) :
    Integrable (fun y => basis α y i*hY a y*E y) (spectralY α) := by
  obtain ⟨l,u,hl,H⟩ := hY_bounds a
  have hu : 0≤u := hl.le.trans ((H 0).1.trans (H 0).2)
  have Hi := ((spectral_basis α ha i).1.abs).const_mul (4*u)
  apply Integrable.mono' Hi
  · exact (((basis_continuous α i).mul (hY_continuous a)).measurable.mul
      (measurable_const.div (measurable_id.add_const _))).aestronglyMeasurable
  · filter_upwards [spectral_nonneg α] with y hy
    have hE : 0≤E y ∧ E y≤4 := by
      unfold E
      exact ⟨by positivity,(div_le_iff₀ (by positivity : 0<y+1/4)).mpr (by linarith)⟩
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hl.le.trans (H y).1),abs_of_nonneg hE.1]
    calc
      _ ≤ |basis α y i| *u*4 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (H y).2 (abs_nonneg _)) hE.2 hE.1 (by positivity)
      _ = _ := by ring

theorem q_h_integrable (α a : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    Integrable (fun y => q α y i*q α y j*hY a y) (spectralY α) := by
  obtain ⟨l,u,hl,H⟩ := hY_bounds a
  have K := (spectral_q_product_integrable α ha i j).abs.const_mul u
  apply Integrable.mono' K (((q_continuous α i).mul (q_continuous α j)).mul (hY_continuous a)).aestronglyMeasurable
  filter_upwards with y
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hl.le.trans (H y).1)]
  exact (mul_le_mul_of_nonneg_left (H y).2 (abs_nonneg _)).trans_eq (by ring)

noncomputable def P (α : ℝ) {n : ℕ} (v : Fin n → ℝ) (y : ℝ) : ℝ :=
  ∑ i : Fin n, v i*q α y i

theorem quadratic_gram (μ : Measure ℝ) (α : ℝ) (h : ℝ → ℝ) (n : ℕ)
    (hi : ∀ i j : Fin n, Integrable (fun y => q α y i*q α y j*h y) μ) (v : Fin n → ℝ) :
    v ⬝ᵥ (Qgram μ α h n *ᵥ v) = ∫ y, (P α v y)^2*h y ∂μ := by
  unfold Qgram P Matrix.mulVec dotProduct
  have E : (fun y : ℝ => (∑ i, v i*q α y i)^2*h y) =
      fun y => ∑ i, ∑ j, (v i*v j)*(q α y i*q α y j*h y) := by
    funext y
    rw [pow_two]
    simp_rw [Finset.sum_mul,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E,integral_finset_sum]
  · simp_rw [integral_finset_sum _ (fun j _ => (hi _ j).const_mul _),integral_const_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi'
    apply Finset.sum_congr rfl
    intro j hj'
    ring
  · intro i hi'
    exact integrable_finset_sum _ (fun j hj => (hi i j).const_mul _)

theorem P_sq_integrable (α : ℝ) (ha : 1/2≤α) (n : ℕ) (v : Fin n → ℝ) :
    Integrable (fun y => (P α v y)^2) (spectralY α) := by
  have E : (fun y => (P α v y)^2) =
    fun y => ∑ i, ∑ j, (v i*v j)*(q α y i*q α y j) := by
    funext y
    unfold P
    rw [pow_two]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [E]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ =>
    (spectral_q_product_integrable α ha i j).const_mul _))

theorem P_sq_mass (α : ℝ) (ha : 1/2≤α) (n : ℕ) (v : Fin n → ℝ) :
    (∫ y, (P α v y)^2 ∂spectralY α)=∑ i, (v i)^2 := by
  have H : Qgram (spectralY α) α 1 n=1 := by
    ext i j
    simp only [Qgram,Pi.one_apply,mul_one]
    rw [spectral_integral α ha _ ((q_continuous α i).mul (q_continuous α j)),orthogonality α ha]
    simp [DualHahnGram.delta,Matrix.one_apply,Fin.val_inj]
  have F := quadratic_gram (spectralY α) α 1 n
    (fun i j => by simpa using spectral_q_product_integrable α ha i j) v
  rw [H,Matrix.one_mulVec] at F
  simp only [Pi.one_apply,mul_one] at F
  rw [← F]
  simp [dotProduct,pow_two]

theorem Qgram_positive (α a : ℝ) (ha : 1/2≤α) (n : ℕ) :
    (Qgram (spectralY α) α (hY a) n).PosDef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,star_trivial,Qgram]
    apply integral_congr_ae
    filter_upwards with y
    ring
  · intro v hv
    change 0 < v ⬝ᵥ (Qgram (spectralY α) α (hY a) n *ᵥ v)
    rw [quadratic_gram _ _ _ _ (fun i j => q_h_integrable α a ha i j)]
    obtain ⟨l,u,hl,H⟩ := hY_bounds a
    have hP := P_sq_integrable α ha n v
    have hboth : Integrable (fun y => (P α v y)^2*hY a y) (spectralY α) := by
      have HH := (hP.abs.const_mul u)
      have hPc : Continuous (P α v) := by
        unfold P
        exact continuous_finset_sum _ (fun i _ => continuous_const.mul (q_continuous α i))
      apply Integrable.mono' HH ((hPc.pow 2).mul (hY_continuous a)).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),abs_of_nonneg (hl.le.trans (H y).1)]
      exact (mul_le_mul_of_nonneg_left (H y).2 (sq_nonneg _)).trans_eq (by ring)
    have Hmon := integral_mono_ae (hP.const_mul l) hboth (ae_of_all _ (fun y => by
      change l*(P α v y)^2 ≤ (P α v y)^2*hY a y
      rw [mul_comm l]; exact mul_le_mul_of_nonneg_left (H y).1 (sq_nonneg _)))
    rw [integral_const_mul,P_sq_mass α ha n v] at Hmon
    have hv' : ∃ i, v i≠0 := by
      by_contra! H
      apply hv
      funext i; exact H i
    obtain ⟨i,hi⟩ := hv'
    have hp : 0<∑ k : Fin n, (v k)^2 :=
      Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero hi⟩
    exact (mul_pos hl hp).trans_le Hmon

noncomputable def projectionCoeffs (α a : ℝ) (n : ℕ) : Fin n → ℝ :=
    (Hgram (spectralY α) α (hY a) n)⁻¹ *ᵥ Evec (spectralY α) α (hY a) n

theorem projection_solves (α a : ℝ) (ha : 1/2≤α) (n : ℕ) :
    Hgram (spectralY α) α (hY a) n *ᵥ projectionCoeffs α a n =
      Evec (spectralY α) α (hY a) n := by
  have H := (Qgram_positive α a ha n).det_pos
  rw [Qgram_det _ _ _ _ (fun i j => h_basis_product_integrable α a ha i j)] at H
  unfold projectionCoeffs
  rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr H.ne'),Matrix.one_mulVec]

theorem h_g_identity (a y : ℝ) (hy : 0≤y) :
    hY a y*(1-(a^2+1/4)*E y) = 1-Real.cosh (Real.pi*a)/Real.pi*κ y := by
  unfold E
  rw [hY_identity a y hy]
  unfold κ HilbertWilsonMass.multiplier
  field_simp [Real.pi_ne_zero,(Real.cosh_pos _).ne']

theorem factorization_first (α a : ℝ) (ha : 1/2≤α) (n : ℕ) :
    HilbertOscillations.D n α (Real.cosh (Real.pi*a)) =
      (a^2+1/4)*(Qgram (spectralY α) α (hY a) n).det*
        (E (a^2)-eval α a n ⬝ᵥ projectionCoeffs α a n) := by
  let g : ℝ → ℝ := fun y => 1-Real.cosh (Real.pi*a)/Real.pi*κ y
  have hg : Continuous g := continuous_const.sub (continuous_const.mul κ_continuous)
  have hgb (y : ℝ) : |g y| ≤ 1+Real.cosh (Real.pi*a) := by
    dsimp [g]
    calc
      _ ≤ |(1:ℝ)| + |Real.cosh (Real.pi*a)/Real.pi*κ y| := abs_sub _ _
      _ = 1+(Real.cosh (Real.pi*a)/Real.pi)*κ y := by
        rw [abs_one,abs_of_nonneg (mul_nonneg (by positivity) (κ_nonneg y))]
      _ ≤ _ := by
        have H := mul_le_mul_of_nonneg_left (HilbertWilsonMass.multiplier_bound (Real.sqrt y)).2
          (show 0≤Real.cosh (Real.pi*a)/Real.pi by positivity)
        change Real.cosh (Real.pi*a)/Real.pi*κ y ≤ _ at H
        calc
          _ ≤ 1+Real.cosh (Real.pi*a)/Real.pi*Real.pi := add_le_add_left H _
          _ = _ := by field_simp [Real.pi_ne_zero]
  have hgi (i j : Fin n) := bounded_basis_product α ha g hg _ hgb i j
  have Hmat : Hgram (spectralY α) α g n=Ggram (spectralY α) α (a^2+1/4) (hY a) n := by
    ext i j
    unfold Hgram Ggram
    apply integral_congr_ae
    filter_upwards [spectral_nonneg α] with y hy
    dsimp [g]
    rw [← h_g_identity a y hy]
    ring
  have Hq := Qgram_hilbert α (Real.cosh (Real.pi*a)) ha n
  change Qgram (spectralY α) α g n = _ at Hq
  have HF := factor_exact (spectralY α) α a (by linarith) (hY a) n
    ((spectral_nonneg α).mono (fun y hy => (show y+1/4≠0 by positivity)))
    (fun i j => h_basis_product_integrable α a ha i j) (fun i => h_E_integrable α a ha i)
    _ (projection_solves α a ha n)
  unfold HilbertOscillations.D
  rw [← Hq,Qgram_det _ _ _ _ hgi,Hmat,HF,← Qgram_det _ _ _ _ (fun i j => h_basis_product_integrable α a ha i j)]

#print axioms Qgram_positive
#print axioms projection_solves
#print axioms factorization_first

#print axioms Qgram_hilbert
end ProjectedHilbertFactor
