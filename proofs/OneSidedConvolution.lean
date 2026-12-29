import LogEmbeddingVAll

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace Convolution
namespace OneSidedConvolution
open LogEmbeddingHilbert LogEmbeddingVAll LogEmbeddingVBound LogEmbeddingVPair
open LogEmbeddingFunctional ReferenceSymbolAnalytic
set_option maxHeartbeats 1500000

noncomputable def conv (k x : ℝ→ℝ) : ℝ→ℝ := k ⋆[ContinuousLinearMap.mul ℝ ℝ,volume] x

theorem conv_apply (k x : ℝ→ℝ) (t : ℝ) : conv k x t=∫ u : ℝ,k u*x (t-u) := rfl

theorem convV_eq (a : ℝ) (x : ℝ→ℝ) : conv (HilbertStatement.v a) x=convV a x := rfl

theorem memLp_translate {x : ℝ→ℝ} (hx : MemLp x 2 volume) (t : ℝ) :
    MemLp (fun u => x (t-u)) 2 volume := by
  have Hm := hx.aestronglyMeasurable
  have Ht : AEStronglyMeasurable (fun u => x (t-u)) volume := Hm.comp_quasiMeasurePreserving (quasiMeasurePreserving_sub_left_of_right_invariant volume t)
  rw [memLp_two_iff_integrable_sq Ht]
  exact hx.integrable_sq.comp_sub_left t

theorem conv_integrand (k x : ℝ→ℝ) (hk : MemLp k 2 volume) (hx : MemLp x 2 volume) (t : ℝ) :
    Integrable (fun u => k u*x (t-u)) := by
  exact memLp_one_iff_integrable.mp ((memLp_translate hx t).mul' hk (r:=1))

theorem conv_meas (k x : ℝ→ℝ) (hk : AEStronglyMeasurable k volume) (hx : AEStronglyMeasurable x volume) :
    AEStronglyMeasurable (conv k x) volume :=
  (hk.convolution_integrand (ContinuousLinearMap.mul ℝ ℝ) hx).integral_prod_right'

noncomputable def absInput (x : H) : H := (Lp.memLp x).norm.toLp (fun u => ‖x u‖)

theorem absInput_ae (x : H) : ⇑(absInput x)=ᵐ[volume]fun u => ‖x u‖ :=
  MemLp.coeFn_toLp _

theorem absInput_norm (x : H) : ‖absInput x‖=‖x‖ := by
  rw [absInput,Lp.norm_toLp,Lp.norm_def,eLpNorm_norm]

theorem conv_congr (k : ℝ→ℝ) {x y : ℝ→ℝ} (h : x=ᵐ[volume]y) : conv k x=conv k y :=
  convolution_congr _ (EventuallyEq.rfl) h

theorem dominated_conv (a : ℝ) (k : ℝ→ℝ) (hk : MemLp k 2 volume)
    (hkv : ∀ u, ‖k u‖≤HilbertStatement.v a u) (x : H) (t : ℝ) :
    ‖conv k (⇑x) t‖≤convV a (⇑(absInput x)) t := by
  have HP := conv_integrand (HilbertStatement.v a) (fun u => ‖x u‖) (v_memLp a) (Lp.memLp x).norm t
  rw [← convV_eq,conv_congr _ (absInput_ae x),conv_apply,conv_apply]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono_of_nonneg (Eventually.of_forall (fun _ => norm_nonneg _)) HP
  filter_upwards with u
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hkv u) (norm_nonneg _)

theorem dominated_memLp (a α : ℝ) (ha : 0<a) (hα : 1/2≤α)
    (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hkv : ∀ u,‖k u‖≤HilbertStatement.v a u) (x : H) :
    MemLp (conv k (⇑x)) 2 volume := by
  exact (convV_memLp_all a α ha hα (absInput x)).mono'
    (conv_meas k _ hk.aestronglyMeasurable (Lp.aestronglyMeasurable x))
    (Eventually.of_forall (dominated_conv a k hk hkv x))

#print axioms conv_integrand
#print axioms conv_meas
#print axioms dominated_conv
#print axioms dominated_memLp
end OneSidedConvolution
