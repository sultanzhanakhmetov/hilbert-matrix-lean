import OneSidedConvolution

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace Convolution
namespace WeightedConvolution
open OneSidedConvolution LogEmbeddingHilbert LogEmbeddingStrong
set_option maxHeartbeats 1000000

noncomputable def weight (k : ℝ→ℝ) (t : ℝ) : ℝ := t*k t

theorem conv_integrable_real (k l : ℝ→ℝ) (hk : Integrable k) (hl : Integrable l) :
    Integrable (conv k l) := hk.integrable_convolution _ hl

theorem conv_translate_norm (k : ℝ→ℝ) (hk : MemLp k 2 volume) (t : ℝ) :
    ‖(memLp_translate hk t).toLp (fun u => k (t-u))‖=‖hk.toLp k‖ := by
  apply le_antisymm
  all_goals
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (norm_nonneg _)
    rw [L2_norm_sq,L2_norm_sq]
    have H1 : (∫ u : ℝ, ((memLp_translate hk t).toLp (fun u => k (t-u)) u)^2)=∫ u : ℝ,k (t-u)^2 := by
      apply integral_congr_ae
      filter_upwards [(memLp_translate hk t).coeFn_toLp] with u hu
      rw [hu]
    have H2 : (∫ u : ℝ, (hk.toLp k u)^2)=∫ u : ℝ,k u^2 := by
      apply integral_congr_ae
      filter_upwards [hk.coeFn_toLp] with u hu
      rw [hu]
    have H3 := integral_sub_left_eq_self (fun u => k u^2) volume t
    rw [H1,H2,H3]

theorem conv_L2_bound (k l : ℝ→ℝ) (hk : MemLp k 2 volume) (hl : MemLp l 2 volume) (t : ℝ) :
    ‖conv k l t‖≤‖hk.toLp k‖*‖hl.toLp l‖ := by
  let hlt := memLp_translate hl t
  have H : conv k l t=⟪hk.toLp k,hlt.toLp (fun u => l (t-u))⟫_ℝ := by
    rw [conv_apply,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp,hlt.coeFn_toLp] with u h1 h2
    rw [h1,h2]
    simp [mul_comm]
  rw [H,← conv_translate_norm l hl t]
  exact norm_inner_le_norm _ _

theorem conv_L1L2_memLp (k l : ℝ→ℝ) (hk : MemLp k 2 volume) (hl : MemLp l 2 volume)
    (hki : Integrable k) (hli : Integrable l) : MemLp (conv k l) 2 volume := by
  have HI := conv_integrable_real k l hki hli
  rw [memLp_two_iff_integrable_sq HI.aestronglyMeasurable]
  simpa [pow_two] using HI.bdd_mul HI.aestronglyMeasurable ⟨_,conv_L2_bound k l hk hl⟩

/-- Multiplication by the coordinate is a derivation of convolution. -/
theorem weight_conv (k l : ℝ→ℝ)
    (hk : MemLp k 2 volume) (hl : MemLp l 2 volume)
    (hwk : MemLp (weight k) 2 volume) (hwl : MemLp (weight l) 2 volume) :
    weight (conv k l)=conv (weight k) l+conv k (weight l) := by
  funext t
  simp only [weight,Pi.add_apply]
  rw [conv_apply,conv_apply,conv_apply,← integral_const_mul,
    ← integral_add (conv_integrand _ _ hwk hl t) (conv_integrand _ _ hk hwl t)]
  apply integral_congr_ae
  filter_upwards with u
  unfold weight
  ring

#print axioms conv_L2_bound
#print axioms conv_L1L2_memLp
#print axioms weight_conv
end WeightedConvolution
