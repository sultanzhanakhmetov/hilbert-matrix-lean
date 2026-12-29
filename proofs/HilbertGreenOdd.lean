import HilbertGreenDerivativeBound
import HilbertOddKernel
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertGreenOdd
open HilbertGreenConvolutionDeriv HilbertGreenDerivativeBound
set_option maxHeartbeats 1500000
noncomputable def g1 (s:ℝ) := if 0<s then (-1/2:ℝ)*Real.exp (-s/2) else if s<0 then (1/2:ℝ)*Real.exp (s/2) else 0

theorem g1_odd (s:ℝ) : g1 (-s)= -g1 s := by
  rcases lt_trichotomy s 0 with hs|rfl|hs
  · simp [g1,hs,show 0< -s by linarith,show ¬0<s by linarith];ring
  · simp [g1]
  · simp [g1,hs,show -s<0 by linarith,show ¬0< -s by linarith];ring

theorem g1_meas : Measurable g1 := by
  unfold g1
  apply Measurable.ite (measurableSet_lt measurable_const measurable_id)
  · fun_prop
  · apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop

theorem g1_bound (s:ℝ) : |g1 s|≤1/2 := by
  unfold g1
  split
  · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    norm_num
    have H:=Real.exp_le_one_iff.mpr (show -s/2≤0 by linarith)
    linarith
  · split
    · rw [abs_mul,abs_of_pos (Real.exp_pos _)]
      norm_num
      have H:=Real.exp_le_one_iff.mpr (show s/2≤0 by linarith)
      linarith
    · norm_num

theorem green_odd_identity (p:ℝ→ℝ) (hp:Continuous p) (hpi:IntegrableOn p (Ici 0)) (t:ℝ) (ht:0≤t) :
    G1 p (b p) t=∫ u in Ici (0:ℝ),g1 (t-u)*p u := by
  have HI : IntegrableOn (fun u:ℝ=>g1 (t-u)*p u) (Ici 0) := by
    apply (hpi.norm.const_mul (1/2:ℝ)).mono'
    · exact ((g1_meas.comp (measurable_const.sub measurable_id)).mul hp.measurable).aestronglyMeasurable
    · filter_upwards with u
      rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (g1_bound _) (abs_nonneg _)
  have HD : Disjoint (Ico (0:ℝ) t) (Ici t) := by
    apply Set.disjoint_left.mpr
    intro u h1 h2
    exact not_lt_of_ge h2 h1.2
  have HE : Ico (0:ℝ) t∪Ici t=Ici 0 := by
    ext u
    simp only [mem_union,mem_Ico,mem_Ici]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact ht.trans h
    · intro hu
      rcases lt_or_ge u t with h|h
      · exact Or.inl ⟨hu,h⟩
      · exact Or.inr h
  have HS:=setIntegral_union HD measurableSet_Ici
    (HI.mono_set (fun u hu=>hu.1)) (HI.mono_set (fun u hu=>ht.trans hu))
  rw [HE] at HS
  rw [integral_Ici_eq_integral_Ioi (x:=t)] at HS
  -- split at the cusp: change Ico to interval integral after ignoring endpoints
  have H1 : (∫ u in Ico (0:ℝ) t,g1 (t-u)*p u)=(-1/2:ℝ)*A p t := by
    unfold A
    rw [intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ico,
      ← integral_const_mul,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ico
    intro u hu
    have H:0<t-u:=sub_pos.mpr hu.2
    change g1 (t-u)*p u=(-1/2:ℝ)*(Real.exp (-t/2)*(Real.exp (u/2)*p u))
    unfold g1
    rw [if_pos H,show -(t-u)/2= -t/2+u/2 by ring,Real.exp_add]
    ring
  have H2 : (∫ u in Ioi t,g1 (t-u)*p u)=(1/2:ℝ)*B p (b p) t := by
    rw [right_identity p hp hpi t ht,← integral_const_mul,← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have H:t-u<0:=sub_neg.mpr hu
    change g1 (t-u)*p u=(1/2:ℝ)*(Real.exp (t/2)*(Real.exp (-u/2)*p u))
    unfold g1
    rw [if_neg (by linarith),if_pos H,show (t-u)/2=t/2+(-u/2) by ring,Real.exp_add]
    ring
  rw [HS,H1,H2]
  rfl

#print axioms g1_odd
#print axioms g1_bound
#print axioms green_odd_identity
end HilbertGreenOdd
