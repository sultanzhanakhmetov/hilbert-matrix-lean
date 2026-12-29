import Hilbert18MinusDominated
import OneSidedOperators
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace Hilbert18MinusOneSided
open OneSidedConvolution OneSidedOperators LogEmbeddingHilbert LogEmbeddingVAll LogEmbeddingVBound LogEmbeddingVPair LogEmbeddingFunctional HilbertBelowSymbol LogEmbeddingHalfline Hilbert18MinusConvolution Hilbert18MinusDominated Hilbert18MinusKernel Hilbert18MinusKernelSign Hilbert18MinusLp
open Hilbert18MinusKernel
set_option maxHeartbeats 1500000
variable (d:ℝ) (hd:0≤d) (hd1:True)
variable (α : ℝ) (hα : 1/2≤α)
variable (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hkv : ∀ u,‖k u‖≤|w d u|)
noncomputable def convLin_below : H→ₗ[ℝ] H where
  toFun x := (Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).toLp (conv k (⇑x))
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv (x+y)).coeFn_toLp,
      (Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).coeFn_toLp,
      (Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv y).coeFn_toLp,
      Lp.coeFn_add ((Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).toLp _) ((Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv y).toLp _)] with t ht hx hy hxy
    rw [ht,hxy]
    simp only [Pi.add_apply]
    rw [hx,hy,conv_congr _ (Lp.coeFn_add x y)]
    simp only [conv_apply,Pi.add_apply,mul_add]
    exact integral_add (conv_integrand k (⇑x) hk (Lp.memLp x) t) (conv_integrand k (⇑y) hk (Lp.memLp y) t)
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv (c • x)).coeFn_toLp,
      (Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).coeFn_toLp,
      Lp.coeFn_smul c ((Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).toLp _)] with t ht hx hcx
    simp only [RingHom.id_apply]
    rw [ht,hcx]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hx,conv_congr _ (Lp.coeFn_smul c x)]
    simp only [conv_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [show ∀ u : ℝ,k u*(c*x (t-u))=c*(k u*x (t-u)) by intro u; ring]
    rw [integral_const_mul]


theorem convLin_norm_below (x : H) : ‖convLin_below d hd hd1 α hα k hk hkv x‖≤‖slim α hα (U ((beta d)))‖*‖x‖ := by
  have H : ‖convLin_below d hd hd1 α hα k hk hkv x‖≤‖slim α hα (U ((beta d))) (absInput x)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).coeFn_toLp,slim_v_ae_below d hd hd1 α hα (absInput x)] with t ht hs
    change ‖((Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).toLp _) t‖≤_
    rw [ht,hs]
    exact (Hilbert18MinusDominated.dominated_conv d hd hd1 k hk hkv x t).trans (by calc
      _ ≤ |σ d*conv (w d) (⇑(absInput x)) t|:=le_abs_self _
      _ = _:=by rw [abs_mul,sigma_abs,one_mul,Real.norm_eq_abs])
  exact H.trans (by simpa [absInput_norm] using (slim α hα (U ((beta d)))).le_opNorm (absInput x))


noncomputable def convOp_below : H→L[ℝ] H :=
  (convLin_below d hd hd1 α hα k hk hkv).mkContinuous ‖slim α hα (U ((beta d)))‖ (convLin_norm_below d hd hd1 α hα k hk hkv)


theorem convOp_ae_below (x : H) : ⇑(convOp_below d hd hd1 α hα k hk hkv x)=ᵐ[volume]conv k (⇑x) :=
  (Hilbert18MinusDominated.dominated_memLp d hd hd1 α hα k hk hkv x).coeFn_toLp


noncomputable def vp (d:ℝ):ℝ→ℝ:=(Ici 0).indicator (w d)
noncomputable def vm (d:ℝ):ℝ→ℝ:=(Iio 0).indicator (w d)

theorem vp_memLp (d:ℝ) (hd:0≤d) (hd1:True):MemLp (vp d) 2 volume:=(w_memLp d hd hd1).indicator measurableSet_Ici
theorem vm_memLp (d:ℝ) (hd:0≤d) (hd1:True):MemLp (vm d) 2 volume:=(w_memLp d hd hd1).indicator measurableSet_Iio
theorem vp_dom (d u:ℝ):‖vp d u‖≤|w d u|:=by
  by_cases h:u∈Ici (0:ℝ)
  · simp [vp,indicator_of_mem h,Real.norm_eq_abs]
  · simp [vp,indicator_of_notMem h]
theorem vm_dom (d u:ℝ):‖vm d u‖≤|w d u|:=by
  by_cases h:u∈Iio (0:ℝ)
  · simp [vm,indicator_of_mem h,Real.norm_eq_abs]
  · simp [vm,indicator_of_notMem h]
theorem vp_vm (d u:ℝ):vp d u+vm d u=w d u:=by
  by_cases h:0≤u
  · simp [vp,vm,h,indicator_of_mem (mem_Ici.mpr h),indicator_of_notMem (show u∉Iio (0:ℝ) from not_lt_of_ge h)]
  · simp [vp,vm,h,indicator_of_notMem (show u∉Ici (0:ℝ) from h),indicator_of_mem (mem_Iio.mpr (lt_of_not_ge h))]

noncomputable def Vp_below (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  convOp_below d hd hd1 α hα (vp d) (vp_memLp d hd hd1) (vp_dom d)

noncomputable def Vm_below (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  convOp_below d hd hd1 α hα (vm d) (vm_memLp d hd hd1) (vm_dom d)


theorem split_V_below (α : ℝ) (hα : 1/2≤α) :
    Vp_below d hd hd1 α hα+Vm_below d hd hd1 α hα=slim α hα (U ((beta d))) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [convOp_ae_below d hd hd1 α hα (vp d) (vp_memLp d hd hd1) (vp_dom d) x,
    convOp_ae_below d hd hd1 α hα (vm d) (vm_memLp d hd hd1) (vm_dom d) x,
    Lp.coeFn_add (Vp_below d hd hd1 α hα x) (Vm_below d hd hd1 α hα x),
    slim_v_ae_below d hd hd1 α hα x] with t hp hm ht hs
  change (Vp_below d hd hd1 α hα x+Vm_below d hd hd1 α hα x) t=_
  rw [ht,hs]
  change Vp_below d hd hd1 α hα x t+Vm_below d hd hd1 α hα x t=_
  change Vp_below d hd hd1 α hα x t=conv (vp d) (⇑x) t at hp
  change Vm_below d hd hd1 α hα x t=conv (vm d) (⇑x) t at hm
  rw [hp,hm,conv_apply,conv_apply,← integral_add
    (conv_integrand _ _ (vp_memLp d hd hd1) (Lp.memLp x) t) (conv_integrand _ _ (vm_memLp d hd hd1) (Lp.memLp x) t)]
  unfold conv
  apply integral_congr_ae
  filter_upwards with u
  rw [← add_mul,vp_vm]
  rfl

#print axioms convLin_norm_below
#print axioms convOp_ae_below
#print axioms split_V_below
end Hilbert18MinusOneSided
