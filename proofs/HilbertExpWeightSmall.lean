import HilbertPolyExpIntegrable
open Filter Set MeasureTheory
open scoped Topology
namespace HilbertExpWeightSmall
open HilbertPolyExpIntegrable
set_option maxHeartbeats 1000000

theorem exp_sub_one_bound (x : ℝ) (hx : 0≤x) : 0≤Real.exp x-1 ∧ Real.exp x-1≤x*Real.exp x := by
  constructor
  · exact sub_nonneg.mpr (Real.one_le_exp_iff.mpr hx)
  · have H:=Real.add_one_le_exp (-x)
    have J:=mul_le_mul_of_nonneg_right H (Real.exp_nonneg x)
    rw [Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne'] at J
    nlinarith

theorem weight_change (k : ℝ→ℝ) (hk : AEStronglyMeasurable k volume) (r C : ℝ)
    (hr : 0<r) (hC : 0≤C) (Hk : ∀ t,|k t|≤C*Real.exp (-r*|t|)) :
    ∃ M>0,∀ δ∈Icc (0:ℝ) (r/2),
    Integrable (fun t=>|k t| *(Real.exp (δ*|t|)-1)) ∧
      (∫ t:ℝ,|k t| *(Real.exp (δ*|t|)-1))≤M*δ := by
  let g := major 1 (r/2)
  have Hg := major_integrable 1 (r/2) (by positivity)
  have Hg0 : ∀ t,0≤g t := by intro t;unfold g major;positivity
  have Hgi : 0≤∫ t:ℝ,g t := integral_nonneg Hg0
  refine ⟨1+C*(∫ t:ℝ,g t),by positivity,?_⟩
  intro δ hδ
  have hd : 0≤δ := hδ.1
  have hd' : δ≤r/2 := hδ.2
  let f:=fun t:ℝ=>|k t| *(Real.exp (δ*|t|)-1)
  have Hf0 (t:ℝ) : 0≤f t := mul_nonneg (abs_nonneg _) (exp_sub_one_bound _ (by positivity)).1
  have Hpoint (t:ℝ) : f t≤(C*δ)*g t := by
    have H1 := (exp_sub_one_bound (δ*|t|) (by positivity)).2
    calc
      _ ≤ (C*Real.exp (-r*|t|))*(δ*|t| *Real.exp (δ*|t|)) :=
        mul_le_mul (Hk t) H1 (exp_sub_one_bound _ (by positivity)).1 (by positivity)
      _ = C*δ*|t| *Real.exp ((δ-r)*|t|) := by rw [show (δ-r)*|t|=δ*|t|+(-r*|t|) by ring,Real.exp_add];ring
      _ ≤ C*δ*(1+|t|)*Real.exp (-(r/2)*|t|) := by
        have Hexp := Real.exp_le_exp.mpr (show (δ-r)*|t|≤-(r/2)*|t| by nlinarith [mul_le_mul_of_nonneg_right hd' (abs_nonneg t)])
        gcongr <;> linarith [abs_nonneg t]
      _ = _ := by simp [g,major];ring
  have HF : Integrable f := (Hg.const_mul (C*δ)).mono'
    (hk.norm.mul ((by fun_prop : Continuous (fun t:ℝ=>Real.exp (δ*|t|)-1)).aestronglyMeasurable)) (ae_of_all _ (fun t=>by
      rw [Real.norm_eq_abs,abs_of_nonneg (Hf0 t)];exact Hpoint t))
  refine ⟨HF,?_⟩
  have HH := integral_mono HF (Hg.const_mul (C*δ)) Hpoint
  rw [integral_const_mul] at HH
  exact HH.trans (by nlinarith)

#print axioms exp_sub_one_bound
#print axioms weight_change
end HilbertExpWeightSmall
