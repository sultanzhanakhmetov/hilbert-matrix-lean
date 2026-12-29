import HilbertHalflinePair
import HilbertPivotInput
import HilbertTaylorQuadratic
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertHalflineVector
open HilbertHalflineInput HilbertExpInputL1 HilbertPivotInput HilbertKernelRegularity
 LogEmbeddingHilbert HilbertReciprocalCoercivity
set_option maxHeartbeats 1000000

theorem vector_bound (η D:ℝ) (hη:0<η) (hD:0≤D) (u:ℝ→ℝ) (x:H)
    (hx:⇑x=ᵐ[volume]HilbertHalflineInput.ext u)
    (HU:∀ t≥0,|u t|≤D*Real.exp (-η*t)) :
    ‖x‖≤D*‖(exp_abs_memLp η hη).toLp (fun t=>Real.exp (-η*|t|))‖ := by
  let R:= (exp_abs_memLp η hη).toLp (fun t=>Real.exp (-η*|t|))
  have H : ‖x‖≤‖D • R‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hx,Lp.coeFn_smul D R,(exp_abs_memLp η hη).coeFn_toLp] with t H1 H2 H3
    rw [H1,H2,Pi.smul_apply,smul_eq_mul]
    change ‖HilbertHalflineInput.ext u t‖≤‖D*R t‖
    change R t=Real.exp (-η*|t|) at H3
    rw [H3]
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg hD,abs_of_pos (Real.exp_pos _)]
    exact ext_decay u η D hD HU t
  exact H.trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hD])

theorem shifted_mem (a d:ℝ) (hd:0≤d) : MemLp (HilbertHalflineInput.ext (fun t=>plus a (t+d))) 2 volume := by
  obtain ⟨D,hD,HD⟩:=shifted_family a (1/4) (by norm_num) (by norm_num)
  have H:=HD d hd
  have hc:ContinuousOn (fun t=>plus a (t+d)) (Ici 0):=fun t ht=>(H.2.1 t ht).continuousWithinAt
  exact (ext_weighted _ (1/4) 0 D (by norm_num) (by norm_num) (by norm_num) hD.le hc (fun t ht=>(H.1 t ht).1)).1

noncomputable def shifted (a d:ℝ) (hd:0≤d) : H :=
  (shifted_mem a d hd).toLp (HilbertHalflineInput.ext (fun t=>plus a (t+d)))

theorem shifted_ae (a d:ℝ) (hd:0≤d) :
    ⇑(shifted a d hd)=ᵐ[volume]HilbertHalflineInput.ext (fun t=>plus a (t+d)) := (shifted_mem a d hd).coeFn_toLp

theorem shifted_norm (a:ℝ) : ∃ C>0,∀ d (hd:0≤d),‖shifted a d hd‖≤C := by
  obtain ⟨D,hD,HD⟩:=shifted_family a (1/4) (by norm_num) (by norm_num)
  let C:=1+D*‖(exp_abs_memLp (1/4) (by norm_num)).toLp (fun t=>Real.exp (-(1/4:ℝ)*|t|))‖
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro d hd
  exact (vector_bound (1/4) D (by norm_num) hD.le _ _ (shifted_ae a d hd) (fun t ht=>((HD d hd).1 t ht).1)).trans (by dsimp [C];linarith)

#print axioms shifted_ae
#print axioms shifted_norm
#print axioms vector_bound
end HilbertHalflineVector
