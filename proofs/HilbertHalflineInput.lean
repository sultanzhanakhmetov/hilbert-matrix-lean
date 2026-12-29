import HilbertExpInputL1
import HilbertExpClipMultiplication
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertHalflineInput
open HilbertExpClipMultiplication HilbertKWSymmetricBounds
set_option maxHeartbeats 1000000

noncomputable def ext (u : ℝ→ℝ) := (Ici (0:ℝ)).indicator u

theorem continuous_ext (u : ℝ→ℝ) (hu : ContinuousOn u (Ici 0)) :
    Continuous (fun t:ℝ=>u (max 0 t)) :=
  hu.comp_continuous (by fun_prop) (fun t=>mem_Ici.mpr (le_max_left _ _))

theorem ext_meas (u : ℝ→ℝ) (hu : ContinuousOn u (Ici 0)) :
    AEStronglyMeasurable (ext u) volume := by
  have E : ext u=(Ici 0).indicator (fun t=>u (max 0 t)) := by
    funext t
    by_cases ht:0≤t
    · simp [ext,Set.indicator_of_mem (mem_Ici.mpr ht),max_eq_right ht]
    · simp [ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E]
  exact (continuous_ext u hu).aestronglyMeasurable.indicator measurableSet_Ici

theorem ext_decay (u : ℝ→ℝ) (η D : ℝ) (hD : 0≤D) (U : ∀ t≥0,|u t|≤D*Real.exp (-η*t)) :
    ∀ t:ℝ,|ext u t|≤D*Real.exp (-η*|t|) := by
  intro t
  by_cases ht:0≤t
  · simpa [ext,Set.indicator_of_mem (mem_Ici.mpr ht),abs_of_nonneg ht] using U t ht
  · simp [ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)];positivity

theorem ext_weighted (u : ℝ→ℝ) (η δ D : ℝ) (hη : 0<η) (hδ : 0≤δ) (hδη : δ<η)
    (hD : 0≤D) (hu : ContinuousOn u (Ici 0)) (U : ∀ t≥0,|u t|≤D*Real.exp (-η*t)) :
    MemLp (ext u) 2 volume ∧ MemLp (fun t=>Real.exp (δ*max 0 t)*ext u t) 2 volume := by
  have H := (weighted_mem (ext u) (ext_meas u hu) η 0 D (by norm_num) hη hD (ext_decay u η D hD U)).2
  have H0 : MemLp (ext u) 2 volume := by
    have Habs : MemLp (fun t=>|ext u t|) 2 volume := by simpa using H
    exact (memLp_norm_iff (ext_meas u hu)).mp (by simpa only [Real.norm_eq_abs] using Habs)
  have Hδ := (weighted_mem (ext u) (ext_meas u hu) η δ D hδ hδη hD (ext_decay u η D hD U)).2
  have E : (fun t=>Real.exp (δ*|t|)*|ext u t|) =
      fun t=>‖Real.exp (δ*max 0 t)*ext u t‖ := by
    funext t
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    by_cases ht:0≤t
    · rw [abs_of_nonneg ht,max_eq_right ht]
    · simp [ext,Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht)]
  rw [E] at Hδ
  exact ⟨H0,(memLp_norm_iff ((by fun_prop : Continuous (fun t:ℝ=>Real.exp (δ*max 0 t))).aestronglyMeasurable.mul (ext_meas u hu))).mp Hδ⟩

#print axioms ext_weighted
end HilbertHalflineInput
