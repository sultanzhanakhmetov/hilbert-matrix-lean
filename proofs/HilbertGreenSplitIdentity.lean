import HilbertGreenConvolutionDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertGreenSplitIdentity
open HilbertGreenConvolutionDeriv
set_option maxHeartbeats 1000000

noncomputable def green (z : ℝ→ℝ) (t : ℝ) := ∫ u in Ici (0:ℝ),Real.exp (-|t-u|/2)*z u

theorem green_split (z : ℝ→ℝ) (hz : Continuous z) (hzi : IntegrableOn z (Ici 0)) (t : ℝ) (ht : 0≤t) :
    green z t=G z (∫ u in Ici (0:ℝ),Real.exp (-u/2)*z u) t := by
  have HR : IntegrableOn (fun u:ℝ=>Real.exp (-u/2)*z u) (Ici 0) := by
    apply hzi.norm.mono' ((by fun_prop : Continuous (fun u:ℝ=>Real.exp (-u/2)*z u)).aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Ici] with u hu
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by linarith [show 0≤u from hu]))
  have Hgreen (s:Set ℝ) (hs:s⊆Ici 0) : IntegrableOn (fun u:ℝ=>Real.exp (-|t-u|/2)*z u) s := by
    apply (hzi.mono_set hs).norm.mono' ((by fun_prop : Continuous (fun u:ℝ=>Real.exp (-|t-u|/2)*z u)).aestronglyMeasurable)
    filter_upwards with u
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t-u)]))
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
  have HS := setIntegral_union HD measurableSet_Ioi (Hgreen _ (fun u hu=>hu.1)) (Hgreen _ (fun u hu=>ht.trans hu.le))
  rw [HE] at HS
  unfold green G A B
  rw [HS]
  have H1 : (∫ u in Icc (0:ℝ) t,Real.exp (-|t-u|/2)*z u)=
      Real.exp (-t/2)*(∫ u:ℝ in (0:ℝ)..t,Real.exp (u/2)*z u) := by
    rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    change Real.exp (-|t-u|/2)*z u=Real.exp (-t/2)*(Real.exp (u/2)*z u)
    rw [abs_of_nonneg (sub_nonneg.mpr hu.2)]
    rw [show -(t-u)/2= -t/2+u/2 by ring,Real.exp_add]
    ring
  have H2 : (∫ u in Ioi t,Real.exp (-|t-u|/2)*z u)=
      Real.exp (t/2)*(∫ u in Ioi t,Real.exp (-u/2)*z u) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    change Real.exp (-|t-u|/2)*z u=Real.exp (t/2)*(Real.exp (-u/2)*z u)
    rw [abs_of_nonpos (sub_nonpos.mpr (show t≤u from (show t<u from hu).le))]
    rw [show -(-(t-u))/2=t/2+(-u/2) by ring,Real.exp_add]
    ring
  have H3 := setIntegral_union HD measurableSet_Ioi (HR.mono_set (fun u hu=>hu.1)) (HR.mono_set (fun u hu=>ht.trans hu.le))
  rw [HE,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le ht] at H3
  rw [H1,H2]
  congr 1
  rw [H3]
  ring

#print axioms green_split
end HilbertGreenSplitIdentity
