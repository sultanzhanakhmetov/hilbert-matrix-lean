import HilbertGreenSplitIdentity
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertGreenDerivativeBound
open HilbertGreenConvolutionDeriv HilbertGreenSplitIdentity
set_option maxHeartbeats 1000000

noncomputable def b (z:ℝ→ℝ) := ∫ u in Ici (0:ℝ),Real.exp (-u/2)*z u

theorem right_identity (z : ℝ→ℝ) (hz : Continuous z) (hzi : IntegrableOn z (Ici 0)) (t : ℝ) (ht : 0≤t) :
    B z (b z) t=Real.exp (t/2)*(∫ u in Ioi t,Real.exp (-u/2)*z u) := by
  have HR : IntegrableOn (fun u:ℝ=>Real.exp (-u/2)*z u) (Ici 0) := by
    apply hzi.norm.mono' ((by fun_prop : Continuous (fun u:ℝ=>Real.exp (-u/2)*z u)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [show 0≤u from hu]))
  have HD : Disjoint (Icc (0:ℝ) t) (Ioi t) := by
    apply Set.disjoint_left.mpr;intro u h1 h2;exact not_lt_of_ge h1.2 h2
  have HE : Icc (0:ℝ) t∪Ioi t=Ici 0 := by
    ext u
    simp only [mem_union,mem_Icc,mem_Ioi,mem_Ici]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact ht.trans h.le
    · intro hu
      rcases le_or_gt u t with h|h
      · exact Or.inl ⟨hu,h⟩
      · exact Or.inr h
  have H := setIntegral_union HD measurableSet_Ioi (HR.mono_set (fun u hu=>hu.1)) (HR.mono_set (fun u hu=>ht.trans hu.le))
  rw [HE,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht] at H
  unfold B b
  congr 1
  linarith

theorem A_abs (z : ℝ→ℝ) (t : ℝ) (ht : 0≤t) :
    |A z t|≤A (fun s=>|z s|) t := by
  unfold A
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [intervalIntegral.integral_of_le ht,intervalIntegral.integral_of_le ht,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]

theorem B_abs (z : ℝ→ℝ) (hz : Continuous z) (hzi : IntegrableOn z (Ici 0)) (t : ℝ) (ht : 0≤t) :
    |B z (b z) t|≤B (fun s=>|z s|) (b (fun s=>|z s|)) t := by
  rw [right_identity z hz hzi t ht,right_identity (fun s=>|z s|) hz.abs hzi.abs t ht,abs_mul,abs_of_pos (Real.exp_pos _)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]

theorem G1_bound (z : ℝ→ℝ) (hz : Continuous z) (hzi : IntegrableOn z (Ici 0)) (t : ℝ) (ht : 0≤t) :
    |G1 z (b z) t|≤(1/2:ℝ)*green (fun s=>|z s|) t := by
  unfold G1
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonpos (by norm_num : (-1/2:ℝ)≤0),abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  rw [green_split _ hz.abs hzi.abs t ht]
  unfold G b
  calc
    _ ≤ (1/2:ℝ)*A (fun s=>|z s|) t+(1/2:ℝ)*B (fun s=>|z s|) (b (fun s=>|z s|)) t := by
      have H1 := mul_le_mul_of_nonneg_left (A_abs z t ht) (by norm_num : 0≤(1/2:ℝ))
      have H2 := mul_le_mul_of_nonneg_left (B_abs z hz hzi t ht) (by norm_num : 0≤(1/2:ℝ))
      unfold b at H2
      norm_num at ⊢
      exact add_le_add H1 H2
    _ = _ := by unfold b;ring

#print axioms G1_bound
end HilbertGreenDerivativeBound
