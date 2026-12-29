import OneSidedConvolution
import LogEmbeddingHalfline

open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace OneSidedOperators
open OneSidedConvolution LogEmbeddingHilbert LogEmbeddingVAll LogEmbeddingVBound LogEmbeddingVPair
open LogEmbeddingFunctional ReferenceSymbolAnalytic LogEmbeddingHalfline
set_option maxHeartbeats 1200000

variable (a α : ℝ) (ha : 0<a) (hα : 1/2≤α)
variable (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hkv : ∀ u,‖k u‖≤HilbertStatement.v a u)

noncomputable def convLin : H→ₗ[ℝ] H where
  toFun x := (dominated_memLp a α ha hα k hk hkv x).toLp (conv k (⇑x))
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(dominated_memLp a α ha hα k hk hkv (x+y)).coeFn_toLp,
      (dominated_memLp a α ha hα k hk hkv x).coeFn_toLp,
      (dominated_memLp a α ha hα k hk hkv y).coeFn_toLp,
      Lp.coeFn_add ((dominated_memLp a α ha hα k hk hkv x).toLp _) ((dominated_memLp a α ha hα k hk hkv y).toLp _)] with t ht hx hy hxy
    rw [ht,hxy]
    simp only [Pi.add_apply]
    rw [hx,hy,conv_congr _ (Lp.coeFn_add x y)]
    simp only [conv_apply,Pi.add_apply,mul_add]
    exact integral_add (conv_integrand k (⇑x) hk (Lp.memLp x) t) (conv_integrand k (⇑y) hk (Lp.memLp y) t)
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(dominated_memLp a α ha hα k hk hkv (c • x)).coeFn_toLp,
      (dominated_memLp a α ha hα k hk hkv x).coeFn_toLp,
      Lp.coeFn_smul c ((dominated_memLp a α ha hα k hk hkv x).toLp _)] with t ht hx hcx
    simp only [RingHom.id_apply]
    rw [ht,hcx]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hx,conv_congr _ (Lp.coeFn_smul c x)]
    simp only [conv_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [show ∀ u : ℝ,k u*(c*x (t-u))=c*(k u*x (t-u)) by intro u; ring]
    rw [integral_const_mul]

theorem convLin_norm (x : H) : ‖convLin a α ha hα k hk hkv x‖≤‖slim α hα (U a)‖*‖x‖ := by
  have H : ‖convLin a α ha hα k hk hkv x‖≤‖slim α hα (U a) (absInput x)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(dominated_memLp a α ha hα k hk hkv x).coeFn_toLp,slim_v_ae a α ha hα (absInput x)] with t ht hs
    change ‖((dominated_memLp a α ha hα k hk hkv x).toLp _) t‖≤_
    rw [ht,hs]
    exact (dominated_conv a k hk hkv x t).trans (le_abs_self _)
  exact H.trans (by simpa [absInput_norm] using (slim α hα (U a)).le_opNorm (absInput x))

noncomputable def convOp : H→L[ℝ] H :=
  (convLin a α ha hα k hk hkv).mkContinuous ‖slim α hα (U a)‖ (convLin_norm a α ha hα k hk hkv)

theorem convOp_ae (x : H) : ⇑(convOp a α ha hα k hk hkv x)=ᵐ[volume]conv k (⇑x) :=
  (dominated_memLp a α ha hα k hk hkv x).coeFn_toLp

noncomputable def vp (a : ℝ) := (Ici (0:ℝ)).indicator (HilbertStatement.v a)
noncomputable def vm (a : ℝ) := (Iio (0:ℝ)).indicator (HilbertStatement.v a)

theorem vp_memLp (a : ℝ) : MemLp (vp a) 2 volume := (v_memLp a).indicator measurableSet_Ici
theorem vm_memLp (a : ℝ) : MemLp (vm a) 2 volume := (v_memLp a).indicator measurableSet_Iio

theorem vp_dom (a u : ℝ) : ‖vp a u‖≤HilbertStatement.v a u := by
  by_cases h : u∈Ici (0:ℝ)
  · simp [vp,Set.indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (v_nonneg_all a u)]
  · simp [vp,Set.indicator_of_notMem h,v_nonneg_all a u]

theorem vm_dom (a u : ℝ) : ‖vm a u‖≤HilbertStatement.v a u := by
  by_cases h : u∈Iio (0:ℝ)
  · simp [vm,Set.indicator_of_mem h,Real.norm_eq_abs,abs_of_nonneg (v_nonneg_all a u)]
  · simp [vm,Set.indicator_of_notMem h,v_nonneg_all a u]

noncomputable def Vp (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) : H→L[ℝ] H :=
  convOp a α ha hα (vp a) (vp_memLp a) (vp_dom a)
noncomputable def Vm (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) : H→L[ℝ] H :=
  convOp a α ha hα (vm a) (vm_memLp a) (vm_dom a)

theorem vp_vm (a u : ℝ) : vp a u+vm a u=HilbertStatement.v a u := by
  by_cases h : 0≤u
  · simp [vp,vm,Set.indicator_of_mem (show u∈Ici (0:ℝ) from h),
      Set.indicator_of_notMem (show u∉Iio (0:ℝ) from not_lt_of_ge h)]
  · simp [vp,vm,Set.indicator_of_mem (show u∈Iio (0:ℝ) from lt_of_not_ge h),
      Set.indicator_of_notMem (show u∉Ici (0:ℝ) from h)]

theorem split_V (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    Vp a α ha hα+Vm a α ha hα=slim α hα (U a) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [convOp_ae a α ha hα (vp a) (vp_memLp a) (vp_dom a) x,
    convOp_ae a α ha hα (vm a) (vm_memLp a) (vm_dom a) x,
    Lp.coeFn_add (Vp a α ha hα x) (Vm a α ha hα x),
    slim_v_ae a α ha hα x] with t hp hm ht hs
  change (Vp a α ha hα x+Vm a α ha hα x) t=_
  rw [ht,hs]
  change Vp a α ha hα x t+Vm a α ha hα x t=_
  change Vp a α ha hα x t=conv (vp a) (⇑x) t at hp
  change Vm a α ha hα x t=conv (vm a) (⇑x) t at hm
  rw [hp,hm,conv_apply,conv_apply,← integral_add
    (conv_integrand _ _ (vp_memLp a) (Lp.memLp x) t) (conv_integrand _ _ (vm_memLp a) (Lp.memLp x) t)]
  unfold convV
  apply integral_congr_ae
  filter_upwards with u
  rw [← add_mul,vp_vm]

#print axioms convLin_norm
#print axioms convOp_ae
#print axioms split_V
end OneSidedOperators
