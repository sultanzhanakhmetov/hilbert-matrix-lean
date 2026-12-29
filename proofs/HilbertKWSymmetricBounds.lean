import HilbertKernelRegularity
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertKWSymmetricBounds
open HilbertKernelRegularity HilbertRetainedTail
set_option maxHeartbeats 1000000

theorem kW_deriv_abs_decay (a r : ℝ) (ha : 0<a) (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ t:ℝ,|iteratedDeriv m (kW a) t|≤C*Real.exp (-r*|t|) := by
  obtain ⟨C,hC,H⟩:=kW_deriv_decay a r hr hr' m
  refine ⟨C,hC,?_⟩
  intro t
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h];exact H t h
  · have E : (fun x:ℝ=>kW a (-x))=kW a := funext (fun x=>kW_even a x ha)
    have D := congrArg (fun f:ℝ→ℝ=>iteratedDeriv m f t) E
    change iteratedDeriv m (fun x=>kW a (-x)) t=iteratedDeriv m (kW a) t at D
    rw [iteratedDeriv_comp_neg] at D
    rw [← D,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonpos h]
    exact H (-t) (by linarith)

theorem weighted_mem (f : ℝ→ℝ) (hf : AEStronglyMeasurable f volume)
    (r δ C : ℝ) (hδ : 0≤δ) (hr : δ<r) (hC : 0≤C)
    (H : ∀ t,|f t|≤C*Real.exp (-r*|t|)) :
    Integrable (fun t=>Real.exp (δ*|t|)*|f t|) ∧
    MemLp (fun t=>Real.exp (δ*|t|)*|f t|) 2 volume := by
  let g:=fun t:ℝ=>Real.exp (δ*|t|)*|f t|
  have Hgm : AEStronglyMeasurable g volume :=
    (by fun_prop : Continuous (fun t:ℝ=>Real.exp (δ*|t|))).aestronglyMeasurable.mul hf.norm
  have Hpoint (t:ℝ) : g t≤C*Real.exp (-(r-δ)*|t|) := by
    calc
      _ ≤ Real.exp (δ*|t|)*(C*Real.exp (-r*|t|)) := mul_le_mul_of_nonneg_left (H t) (Real.exp_nonneg _)
      _ = _ := by rw [show -(r-δ)*|t|=δ*|t|+(-r*|t|) by ring,Real.exp_add];ring
  have H0 (t:ℝ) : 0≤g t := by dsimp [g];positivity
  have HI : Integrable g := ((LogFourierKernel.exp_abs_integrable (r-δ) (by linarith)).const_mul C).mono'
    Hgm (ae_of_all _ (fun t=>by rw [Real.norm_eq_abs,abs_of_nonneg (H0 t)];exact Hpoint t))
  refine ⟨HI,?_⟩
  rw [memLp_two_iff_integrable_sq Hgm]
  have HB (t:ℝ) : ‖g t‖≤C := by
    rw [Real.norm_eq_abs,abs_of_nonneg (H0 t)]
    refine (Hpoint t).trans (mul_le_of_le_one_right hC ?_)
    exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg t])
  simpa [pow_two] using HI.bdd_mul Hgm ⟨C,HB⟩

theorem kW_weighted (a r δ : ℝ) (ha : 0<a) (hδ : 0≤δ) (hr : δ<r) (hr' : r<1/2) (m : ℕ) :
    MemLp (fun t=>Real.exp (δ*|t|)*|iteratedDeriv m (kW a) t|) 2 volume := by
  obtain ⟨C,hC,H⟩:=kW_deriv_abs_decay a r ha (by linarith) hr' m
  have Hcont : Continuous (iteratedDeriv m (kW a)) := ((kW_smooth a m).continuous_iteratedDeriv m (by simp))
  exact (weighted_mem _ Hcont.aestronglyMeasurable r δ C hδ hr hC.le H).2

#print axioms kW_deriv_abs_decay
#print axioms weighted_mem
#print axioms kW_weighted
end HilbertKWSymmetricBounds
