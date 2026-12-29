import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertImproperPrimitive
set_option maxHeartbeats 1000000

theorem Iic_deriv (f : ℝ→ℝ) (hf : AEStronglyMeasurable f volume)
    (H : ∀ t,IntegrableOn f (Iic t)) (t : ℝ) (hc : ContinuousAt f t) :
    HasDerivAt (fun x=>∫ u in Iic x,f u) (f t) t := by
  have Hd := intervalIntegral.integral_hasDerivAt_right (f:=f) (a:=t)
    (IntervalIntegrable.refl (a:=t)) (hf.stronglyMeasurableAtFilter) hc
  have E (x:ℝ) : (∫ u in Iic x,f u)=(∫ u in Iic t,f u)+(∫ u:ℝ in t..x,f u) := by
    linarith [intervalIntegral.integral_Iic_sub_Iic (H t) (H x)]
  convert Hd.const_add (∫ u in Iic t,f u) using 1
  funext x
  exact E x

theorem Ioi_sub_Ioi (f : ℝ→ℝ) (a b : ℝ) (ha : IntegrableOn f (Ioi a)) (hb : IntegrableOn f (Ioi b)) :
    (∫ u in Ioi b,f u)-(∫ u in Ioi a,f u)=-(∫ u:ℝ in a..b,f u) := by
  wlog hab:a≤b generalizing a b
  · rw [intervalIntegral.integral_symm,neg_neg]
    linarith [this b a hb ha (le_of_not_ge hab)]
  have HD : Disjoint (Ioc a b) (Ioi b) := by
    apply Set.disjoint_left.mpr
    intro u hu hu'
    exact not_lt_of_ge hu.2 hu'
  have EU : Ioc a b∪Ioi b=Ioi a := by
    ext u
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (⟨h,_⟩|h)
      · exact h
      · exact hab.trans_lt h
    · intro h
      exact (le_total u b).elim (fun H=>Or.inl ⟨h,H⟩) (fun H=>by
        rcases H.eq_or_lt with rfl|H
        · exact Or.inl ⟨h,le_rfl⟩
        · exact Or.inr H)
  have HI := setIntegral_union HD measurableSet_Ioi (ha.mono_set (fun _ h=>h.1)) hb
  rw [EU] at HI
  rw [intervalIntegral.integral_of_le hab]
  linarith

theorem Ioi_deriv (f : ℝ→ℝ) (hf : AEStronglyMeasurable f volume)
    (H : ∀ t,IntegrableOn f (Ioi t)) (t : ℝ) (hc : ContinuousAt f t) :
    HasDerivAt (fun x=>∫ u in Ioi x,f u) (-f t) t := by
  have Hd := intervalIntegral.integral_hasDerivAt_right (f:=f) (a:=t)
    (IntervalIntegrable.refl (a:=t)) (hf.stronglyMeasurableAtFilter) hc
  have E (x:ℝ) : (∫ u in Ioi x,f u)=(∫ u in Ioi t,f u)-(∫ u:ℝ in t..x,f u) := by
    linarith [Ioi_sub_Ioi f t x (H t) (H x)]
  convert Hd.const_sub (∫ u in Ioi t,f u) using 1
  funext x
  exact E x

#print axioms Iic_deriv
#print axioms Ioi_deriv
end HilbertImproperPrimitive
