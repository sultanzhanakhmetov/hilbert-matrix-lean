import HilbertCriticalConvolution
import OneSidedOperators
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace HilbertCriticalOneSided
open OneSidedConvolution OneSidedOperators LogEmbeddingHilbert LogEmbeddingVAll LogEmbeddingVBound LogEmbeddingVPair LogEmbeddingFunctional ReferenceSymbolAnalytic LogEmbeddingHalfline HilbertCriticalConvolution
set_option maxHeartbeats 1500000
variable (α : ℝ) (hα : 1/2≤α)
variable (k : ℝ→ℝ) (hk : MemLp k 2 volume) (hkv : ∀ u,‖k u‖≤HilbertStatement.v 0 u)
noncomputable def convLin_crit : H→ₗ[ℝ] H where
  toFun x := (dominated_memLp_crit α hα k hk hkv x).toLp (conv k (⇑x))
  map_add' x y := by
    apply Lp.ext
    filter_upwards [(dominated_memLp_crit α hα k hk hkv (x+y)).coeFn_toLp,
      (dominated_memLp_crit α hα k hk hkv x).coeFn_toLp,
      (dominated_memLp_crit α hα k hk hkv y).coeFn_toLp,
      Lp.coeFn_add ((dominated_memLp_crit α hα k hk hkv x).toLp _) ((dominated_memLp_crit α hα k hk hkv y).toLp _)] with t ht hx hy hxy
    rw [ht,hxy]
    simp only [Pi.add_apply]
    rw [hx,hy,conv_congr _ (Lp.coeFn_add x y)]
    simp only [conv_apply,Pi.add_apply,mul_add]
    exact integral_add (conv_integrand k (⇑x) hk (Lp.memLp x) t) (conv_integrand k (⇑y) hk (Lp.memLp y) t)
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [(dominated_memLp_crit α hα k hk hkv (c • x)).coeFn_toLp,
      (dominated_memLp_crit α hα k hk hkv x).coeFn_toLp,
      Lp.coeFn_smul c ((dominated_memLp_crit α hα k hk hkv x).toLp _)] with t ht hx hcx
    simp only [RingHom.id_apply]
    rw [ht,hcx]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [hx,conv_congr _ (Lp.coeFn_smul c x)]
    simp only [conv_apply,Pi.smul_apply,smul_eq_mul]
    simp_rw [show ∀ u : ℝ,k u*(c*x (t-u))=c*(k u*x (t-u)) by intro u; ring]
    rw [integral_const_mul]


theorem convLin_norm_crit (x : H) : ‖convLin_crit α hα k hk hkv x‖≤‖slim α hα (U 0)‖*‖x‖ := by
  have H : ‖convLin_crit α hα k hk hkv x‖≤‖slim α hα (U 0) (absInput x)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(dominated_memLp_crit α hα k hk hkv x).coeFn_toLp,slim_v_ae_crit α hα (absInput x)] with t ht hs
    change ‖((dominated_memLp_crit α hα k hk hkv x).toLp _) t‖≤_
    rw [ht,hs]
    exact (dominated_conv 0 k hk hkv x t).trans (le_abs_self _)
  exact H.trans (by simpa [absInput_norm] using (slim α hα (U 0)).le_opNorm (absInput x))


noncomputable def convOp_crit : H→L[ℝ] H :=
  (convLin_crit α hα k hk hkv).mkContinuous ‖slim α hα (U 0)‖ (convLin_norm_crit α hα k hk hkv)


theorem convOp_ae_crit (x : H) : ⇑(convOp_crit α hα k hk hkv x)=ᵐ[volume]conv k (⇑x) :=
  (dominated_memLp_crit α hα k hk hkv x).coeFn_toLp


noncomputable def Vp_crit (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  convOp_crit α hα (vp 0) (vp_memLp 0) (vp_dom 0)

noncomputable def Vm_crit (α : ℝ) (hα : 1/2≤α) : H→L[ℝ] H :=
  convOp_crit α hα (vm 0) (vm_memLp 0) (vm_dom 0)


theorem split_V_crit (α : ℝ) (hα : 1/2≤α) :
    Vp_crit α hα+Vm_crit α hα=slim α hα (U 0) := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  filter_upwards [convOp_ae_crit α hα (vp 0) (vp_memLp 0) (vp_dom 0) x,
    convOp_ae_crit α hα (vm 0) (vm_memLp 0) (vm_dom 0) x,
    Lp.coeFn_add (Vp_crit α hα x) (Vm_crit α hα x),
    slim_v_ae_crit α hα x] with t hp hm ht hs
  change (Vp_crit α hα x+Vm_crit α hα x) t=_
  rw [ht,hs]
  change Vp_crit α hα x t+Vm_crit α hα x t=_
  change Vp_crit α hα x t=conv (vp 0) (⇑x) t at hp
  change Vm_crit α hα x t=conv (vm 0) (⇑x) t at hm
  rw [hp,hm,conv_apply,conv_apply,← integral_add
    (conv_integrand _ _ (vp_memLp 0) (Lp.memLp x) t) (conv_integrand _ _ (vm_memLp 0) (Lp.memLp x) t)]
  unfold convV
  apply integral_congr_ae
  filter_upwards with u
  rw [← add_mul,vp_vm]

#print axioms convLin_norm_crit
#print axioms convOp_ae_crit
#print axioms split_V_crit
end HilbertCriticalOneSided
