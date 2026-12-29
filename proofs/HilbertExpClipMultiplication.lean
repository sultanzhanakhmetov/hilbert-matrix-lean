import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertExpClipMultiplication
set_option maxHeartbeats 1000000
abbrev H:=Lp ℝ 2 (volume:Measure ℝ)

noncomputable def mulLinear (w : Lp ℝ ⊤ (volume:Measure ℝ)) : H→ₗ[ℝ] H where
  toFun x:=w • x
  map_add' x y:=Lp.add_smul _ _ _
  map_smul' c x:=by simpa using (Lp.smul_comm c w x).symm

noncomputable def mulOp (w : Lp ℝ ⊤ (volume:Measure ℝ)) : H→L[ℝ] H :=
  (mulLinear w).mkContinuous ‖w‖ (fun x=>Lp.norm_smul_le w x)

theorem mulOp_ae (f : ℝ→ℝ) (hf : MemLp f ⊤ volume) (x : H) :
    ⇑(mulOp (hf.toLp f) x)=ᵐ[volume]fun t=>f t*x t := by
  change (hf.toLp f • x : H)=ᵐ[volume]_
  filter_upwards [Lp.coeFn_lpSMul (r:=2) (hf.toLp f) x,hf.coeFn_toLp] with t h1 h2
  rw [h1]
  change hf.toLp f t*x t=f t*x t
  rw [h2]

noncomputable def clip (L t : ℝ) := min L (max 0 t)
noncomputable def weight (δ L t : ℝ) := Real.exp (δ*clip L t)
noncomputable def recip (δ L t : ℝ) := Real.exp (-δ*clip L t)

theorem clip_bounds (L t : ℝ) (hL : 0≤L) : 0≤clip L t ∧ clip L t≤L :=
  ⟨le_min hL (le_max_left _ _),min_le_left _ _⟩

theorem weight_mem (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) : MemLp (weight δ L) ⊤ volume := by
  apply memLp_top_of_bound (by unfold weight clip;fun_prop : Continuous (weight δ L)).aestronglyMeasurable (Real.exp (δ*L))
  exact ae_of_all _ (fun t=>by unfold weight; rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)];exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (clip_bounds L t hL).2 hδ))

theorem recip_mem (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) : MemLp (recip δ L) ⊤ volume := by
  apply memLp_top_of_bound (by unfold recip clip;fun_prop : Continuous (recip δ L)).aestronglyMeasurable 1
  exact ae_of_all _ (fun t=>by
    unfold recip
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (clip_bounds L t hL).1))

noncomputable def W (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) : H→L[ℝ] H :=
  mulOp ((weight_mem δ L hδ hL).toLp (weight δ L))

noncomputable def J (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) : H→L[ℝ] H :=
  mulOp ((recip_mem δ L hδ hL).toLp (recip δ L))

theorem W_ae (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) (x : H) :
    ⇑(W δ L hδ hL x)=ᵐ[volume]fun t=>weight δ L t*x t := mulOp_ae _ _ _

theorem J_ae (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) (x : H) :
    ⇑(J δ L hδ hL x)=ᵐ[volume]fun t=>recip δ L t*x t := mulOp_ae _ _ _

theorem JW (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) :
    J δ L hδ hL*W δ L hδ hL=1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Lp.ext
  change ⇑(J δ L hδ hL (W δ L hδ hL x))=ᵐ[volume]⇑x
  filter_upwards [J_ae δ L hδ hL (W δ L hδ hL x),W_ae δ L hδ hL x] with t h1 h2
  rw [h1,h2]
  unfold weight recip
  rw [← mul_assoc,← Real.exp_add,show -δ*clip L t+δ*clip L t=0 by ring,Real.exp_zero,one_mul]

#print axioms W_ae
#print axioms JW
end HilbertExpClipMultiplication
