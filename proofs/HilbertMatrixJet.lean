import HilbertTransferMatrix
import HilbertJetNorm
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Filter Set Finset
open scoped Topology Matrix.Norms.Operator Matrix NNReal
namespace HilbertMatrixJet
open HilbertTransferMatrix HilbertTransferDefectBound HilbertResidualSmooth HilbertJetNorm HilbertInverseBasis
set_option maxHeartbeats 1000000

noncomputable def entryCLM (i j : Fin 2) : Mat→L[ℝ] ℝ :=
  (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap

noncomputable def singleCLM (i j : Fin 2) : ℝ→L[ℝ] Mat :=
  (Matrix.singleLinearMap ℝ i j).toContinuousLinearMap

theorem entryCLM_apply (i j : Fin 2) (A : Mat) : entryCLM i j A=A i j := rfl

theorem singleCLM_apply (i j : Fin 2) (a : ℝ) : singleCLM i j a=Matrix.single i j a := rfl

theorem mat_smooth_of_entries (f : ℝ→Mat) (x : ℝ) (m : ℕ)
    (h : ∀ i j, ContDiffAt ℝ m (fun z => f z i j) x) : ContDiffAt ℝ m f x := by
  have E : f=(fun z => ∑ i : Fin 2,∑ j : Fin 2,singleCLM i j (f z i j)) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp [singleCLM_apply,Matrix.single]
  rw [E]
  refine ContDiffAt.sum (fun i hi => ContDiffAt.sum (fun j hj => ?_))
  exact (singleCLM i j).contDiff.contDiffAt.comp x (h i j)

theorem iterated_entry (f : ℝ→Mat) (x : ℝ) (m : ℕ) (hf : ContDiffAt ℝ m f x) (i j : Fin 2) :
    iteratedDeriv m (fun z => f z i j) x=iteratedDeriv m f x i j := by
  change iteratedDeriv m ((entryCLM i j)∘f) x=_
  rw [iteratedDeriv_eq_iteratedFDeriv, (entryCLM i j).iteratedFDeriv_comp_left hf le_rfl]
  rfl

theorem mat_norm_le (A : Mat) (K : ℝ) (hK : 0≤K) (h : ∀ i j, |A i j|≤K) :
    ‖A‖≤2*K := by
  rw [Matrix.linfty_opNorm_def]
  let B : ℝ≥0 := ⟨2*K,by positivity⟩
  change ((Finset.univ.sup fun i : Fin 2 => ∑ j : Fin 2, ‖A i j‖₊ : ℝ≥0):ℝ)≤B
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i hi
  apply NNReal.coe_le_coe.mp
  simp only [NNReal.coe_sum,NNReal.coe_mk,coe_nnnorm,Real.norm_eq_abs,B]
  rw [Fin.sum_univ_two]
  linarith [h i 0,h i 1]

theorem transferEntry_smooth (d : Bool) (b σ X a : ℝ) (hX : 0<X)
    (ha : |a*Real.log (1+1/X)|≤1) (i : Fin 2) (m : ℕ) :
    ContDiffAt ℝ m (transferEntry d b σ X i) a := by
  unfold transferEntry
  exact contDiffAt_const.mul ((inverseBasis_entry_smoothAt _ _ _ _ ha i 0 m).mul
    ((residual_smooth d b σ X hX).contDiffAt.of_le (by exact_mod_cast (le_top : (m:ℕ∞)≤⊤))))

theorem D_smooth (b σ X a : ℝ) (hX : 0<X) (ha : |a*Real.log (1+1/X)|≤1) (m : ℕ) :
    ContDiffAt ℝ m (fun z => D b z σ X) a := by
  apply mat_smooth_of_entries
  intro i j
  fin_cases i <;> fin_cases j
  · exact transferEntry_smooth false b σ X a hX ha 0 m
  · exact transferEntry_smooth true b σ X a hX ha 0 m
  · exact transferEntry_smooth false b σ X a hX ha 1 m
  · exact transferEntry_smooth true b σ X a hX ha 1 m

#print axioms mat_smooth_of_entries
#print axioms iterated_entry
#print axioms mat_norm_le
#print axioms D_smooth
end HilbertMatrixJet
