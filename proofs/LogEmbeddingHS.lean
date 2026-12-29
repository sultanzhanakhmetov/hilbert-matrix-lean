import LogEmbeddingConvAll
import LogEmbeddingHalfline

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingHS
open LogEmbeddingHilbert LogEmbeddingDominated LogEmbeddingOffDiagonal LogEmbeddingOperator LogEmbeddingLimit
open LogEmbeddingConv LogEmbeddingConvAll LogEmbeddingHalfline LogEmbeddingStrong
set_option maxHeartbeats 1000000

noncomputable def offErr (α : ℝ) (ha : 1/2≤α) (n : ℕ) : H→L[ℝ] H :=
  negProj.comp ((K α ha n-limOp α ha).comp posProj)

noncomputable def row (α : ℝ) (n : ℕ) (t : ℝ) (u : ℝ) : ℝ :=
  (Ici (0:ℝ)).indicator (fun u => embedded α n t u-k t u) u

theorem row_memLp (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t : ℝ) : MemLp (row α n t) 2 volume := by
  apply (k_row_memLp t).of_le_mul (c:=17)
  · unfold row
    apply Measurable.aestronglyMeasurable
    exact (((embedded_measurable α n).comp (measurable_const.prodMk measurable_id)).sub
      (k_continuous.measurable.comp (measurable_const.prodMk measurable_id))).indicator measurableSet_Ici
  · filter_upwards with u
    unfold row
    by_cases h : u∈Ici (0:ℝ)
    · rw [Set.indicator_of_mem h,Real.norm_eq_abs,Real.norm_eq_abs]
      have HK : 0<k t u := Real.exp_pos _
      rw [abs_of_pos HK]
      have H := embedded_bound α ha n t u
      have H' := (abs_sub (embedded α n t u) (k t u)).trans (add_le_add H (le_of_eq (abs_of_pos (Real.exp_pos _ : 0<k t u))))
      unfold k at *
      linarith
    · rw [Set.indicator_of_notMem h,norm_zero]
      positivity

noncomputable def rowLp (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t : ℝ) : H :=
  (row_memLp α ha n t).toLp (row α n t)

theorem row_inner (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t : ℝ) (f : H) :
    ⟪rowLp α ha n t,f⟫_ℝ = ∫ u : ℝ, row α n t u*f u := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(row_memLp α ha n t).coeFn_toLp] with u hu
  change ⟪rowLp α ha n t u,f u⟫_ℝ=_
  rw [show rowLp α ha n t u=row α n t u from hu]
  simp [mul_comm]

theorem offErr_ae (α : ℝ) (ha : 1/2≤α) (n : ℕ) (f : H) :
    ⇑(offErr α ha n f)=ᵐ[volume]
      (Iio (0:ℝ)).indicator (fun t => ⟪rowLp α ha n t,f⟫_ℝ) := by
  let q := posProj f
  have H1 := negProj_ae ((K α ha n-limOp α ha) q)
  have H2 := Lp.coeFn_sub (K α ha n q) (limOp α ha q)
  have H3 := kernel_apply_ae α ha n q
  have H4 := limOp_ae α ha q
  filter_upwards [H1,H2,H3,H4] with t h1 h2 h3 h4
  change negProj ((K α ha n-limOp α ha) q) t=_
  rw [h1]
  by_cases ht : t∈Iio (0:ℝ)
  · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht]
    change (K α ha n q-limOp α ha q : H) t=_
    rw [h2]
    change (K α ha n q) t-(limOp α ha q) t=_
    rw [h3,h4,row_inner]
    unfold conv
    have HA : Integrable (fun u => embedded α n t u*q u) := by
      apply Integrable.mono' ((k_mul_integrable t q).norm.const_mul 16)
        (((embedded_measurable α n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable q))
      filter_upwards with u
      change ‖embedded α n t u * q u‖≤16*‖k t u*q u‖
      simp only [norm_mul,Real.norm_eq_abs,k,abs_of_pos (Real.exp_pos _)]
      have H := mul_le_mul_of_nonneg_right (embedded_bound α ha n t u) (abs_nonneg (q u))
      convert H using 1 <;> ring
    rw [← integral_sub HA (k_mul_integrable t q)]
    apply integral_congr_ae
    filter_upwards [posProj_ae f] with u hu
    change embedded α n t u * q u-k t u*q u=row α n t u*f u
    rw [show q u=(Ici (0:ℝ)).indicator f u from hu]
    unfold row
    by_cases hs : u∈Ici (0:ℝ)
    · simp [Set.indicator_of_mem hs,sub_mul]
    · simp [Set.indicator_of_notMem hs]
  · rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht]

theorem err_integrable (α : ℝ) (ha : 1/2≤α) (n : ℕ) : Integrable (err α n) μ := by
  apply Integrable.mono' bound_integrable
  · unfold err
    exact (((embedded_measurable α n).sub (by fun_prop)).pow_const _).aestronglyMeasurable
  · exact err_bound α ha n

theorem row_norm_sq (α : ℝ) (ha : 1/2≤α) (n : ℕ) (t : ℝ) :
    ‖rowLp α ha n t‖^2=∫ u in Ioi (0:ℝ), err α n (t,u) := by
  rw [L2_norm_sq,restrict_Ioi_eq_restrict_Ici]
  have HE : (∫ u : ℝ, (rowLp α ha n t u)^2)=∫ u, (row α n t u)^2 := by
    apply integral_congr_ae
    filter_upwards [(row_memLp α ha n t).coeFn_toLp] with u hu
    rw [show rowLp α ha n t u=row α n t u from hu]
  rw [HE,← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with u
  unfold row err k
  by_cases h : u∈Ici (0:ℝ)
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

theorem finite_HS_error (α : ℝ) (ha : 1/2≤α) (n : ℕ)
    {ι : Type*} (b : ι→H) (hb : Orthonormal ℝ b) (s : Finset ι) :
    (∑ i∈s, ‖offErr α ha n (b i)‖^2)≤∫ p, err α n p ∂μ := by
  classical
  have HI (i : ι) : Integrable (fun t : ℝ => (offErr α ha n (b i) t)^2) volume :=
    (Lp.memLp _).integrable_sq
  simp_rw [L2_norm_sq]
  rw [← integral_finset_sum s (fun i _ => HI i)]
  have Hsum : Integrable (fun t : ℝ => ∑ i∈s,(offErr α ha n (b i) t)^2) volume :=
    integrable_finset_sum _ (fun i _ => HI i)
  have Hae : ∀ᵐ t : ℝ ∂volume, ∀ i∈s, offErr α ha n (b i) t=
      (Iio (0:ℝ)).indicator (fun t => ⟪rowLp α ha n t,b i⟫_ℝ) t := by
    rw [Finset.eventually_all]
    exact fun i _ => offErr_ae α ha n (b i)
  have Hsplit : (∫ t : ℝ, ∑ i∈s,(offErr α ha n (b i) t)^2) =
      ∫ t in Iio (0:ℝ), ∑ i∈s,(offErr α ha n (b i) t)^2 := by
    symm
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [Hae] with t ht hn
    apply Finset.sum_eq_zero
    intro i hi
    rw [ht i hi,Set.indicator_of_notMem hn,zero_pow (by norm_num)]
  rw [Hsplit]
  unfold μ
  rw [integral_prod _ (err_integrable α ha n)]
  apply integral_mono_ae Hsum.integrableOn (err_integrable α ha n).integral_prod_left
  filter_upwards [Hae.filter_mono ae_restrict_le,ae_restrict_mem (μ:=volume) (measurableSet_Iio : MeasurableSet (Iio (0:ℝ)))] with t ht hneg
  rw [← row_norm_sq α ha n t]
  have HB := hb.sum_inner_products_le (s:=s) (rowLp α ha n t)
  refine le_trans ?_ HB
  apply Finset.sum_le_sum
  intro i hi
  rw [ht i hi,Set.indicator_of_mem hneg,real_inner_comm,Real.norm_eq_abs,sq_abs]

theorem HS_error_summable (α : ℝ) (ha : 1/2≤α) (n : ℕ)
    {ι : Type*} (b : ι→H) (hb : Orthonormal ℝ b) :
    Summable (fun i => ‖offErr α ha n (b i)‖^2) :=
  summable_of_sum_le (fun _ => sq_nonneg _) (fun s => finite_HS_error α ha n b hb s)

theorem HS_error_tendsto (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : ι→H) (hb : Orthonormal ℝ b) :
    Tendsto (fun n => ∑' i, ‖offErr α ha n (b i)‖^2) atTop (𝓝 0) := by
  apply squeeze_zero (fun _ => tsum_nonneg (fun _ => sq_nonneg _)) _ (offdiagonal_L2 α ha)
  intro n
  exact tsum_le_of_sum_le' (integral_nonneg (fun _ => sq_nonneg _)) (fun s => finite_HS_error α ha n b hb s)

#print axioms row_memLp
#print axioms offErr_ae
#print axioms finite_HS_error
#print axioms HS_error_summable
#print axioms HS_error_tendsto
end LogEmbeddingHS
