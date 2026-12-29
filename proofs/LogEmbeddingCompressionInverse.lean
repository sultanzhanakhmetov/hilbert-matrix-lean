import GreenSpectralCoercive
import LogEmbeddingCompressionProj
import CoerciveCompression

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingCompressionInverse
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingHalfline LogEmbeddingAdjoint
open LogEmbeddingFunctional LogEmbeddingCompressionProj GreenSpectralCoercive CoerciveCompression
open GreenTraceShift GreenSmoothFunctional LogEmbeddingPowerInverse NuclearTrace NuclearSeries
set_option maxHeartbeats 1000000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

noncomputable def extendedN (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (n : ℕ) : H→L[ℝ] H :=
  extended (negEmbedded n) (lift n (smoothOp α ha U))

noncomputable def extendedLim (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) : H→L[ℝ] H :=
  extended negProj (slim α ha U)

theorem extendedN_lower (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (hm0 : 0≤m) (hm1 : m≤1) (n : ℕ) (x : H) :
    m*‖x‖^2≤⟪extendedN α ha U n x,x⟫_ℝ := by
  apply extended_coercive _ _ (embedded_adjoint n) (embedded_idem n) m hm1 hm0
  intro f
  simpa only [range_fixed] using lift_lower α ha U hU m hm n (negEmbedded n f)

theorem extendedLim_lower (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (hm0 : 0≤m) (hm1 : m≤1) (x : H) :
    m*‖x‖^2≤⟪extendedLim α ha U x,x⟫_ℝ := by
  exact extended_coercive _ _ negProj_adjoint negProj_idem m hm1 hm0
    (fun f => slim_lower α ha U hU m hm (negProj f)) x

theorem extended_strong (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (x : H) :
    Tendsto (fun n => extendedN α ha U n x) atTop (𝓝 (extendedLim α ha U x)) := by
  have H1 := strong_mul (‖smoothOp α ha U‖) (fun n => lift_norm n (smoothOp α ha U))
    (U_strong α ha U hU) negEmbedded_strong
  have H2 := strong_mul 1 embedded_norm negEmbedded_strong H1 x
  simp_rw [← mul_assoc] at H2
  have H3 := (H2.add (tendsto_const_nhds (x:=x))).sub (negEmbedded_strong x)
  simpa [extendedN,extendedLim,extended,ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply] using H3

theorem extended_unit (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (hm0 : 0<m) (hm1 : m≤1) :
    (∀ n,IsUnit (extendedN α ha U n)) ∧ IsUnit (extendedLim α ha U) := by
  exact ⟨fun n => coercive_unit _ m hm0 (extendedN_lower α ha U hU m hm hm0.le hm1 n),
    coercive_unit _ m hm0 (extendedLim_lower α ha U hU m hm hm0.le hm1)⟩

theorem inverseN_bound (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (hm0 : 0<m) (hm1 : m≤1) (n : ℕ) :
    ‖Ring.inverse (extendedN α ha U n)‖≤m⁻¹ :=
  inverse_bound _ m hm0 (extendedN_lower α ha U hU m hm hm0.le hm1 n)

/-- Uniformly coercive finite compressions converge strongly, including
their actual bounded inverses on the extended Hilbert space. -/
theorem inverseN_strong (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (hU : ContDiffOn ℝ 3 U (Icc 0 4))
    (m : ℝ) (hm : ∀ y∈Icc 0 4,m≤U y) (hm0 : 0<m) (hm1 : m≤1) (x : H) :
    Tendsto (fun n => Ring.inverse (extendedN α ha U n) x) atTop
      (𝓝 (Ring.inverse (extendedLim α ha U) x)) := by
  have Hunit := extended_unit α ha U hU m hm hm0 hm1
  exact inverse_strong _ _ _ _ m⁻¹ (extended_strong α ha U hU)
    (inverseN_bound α ha U hU m hm hm0 hm1)
    (fun n => Ring.inverse_mul_cancel _ (Hunit.1 n))
    (Ring.mul_inverse_cancel _ Hunit.2) x

#print axioms extendedN_lower
#print axioms extended_unit
#print axioms inverseN_bound
#print axioms inverseN_strong
end LogEmbeddingCompressionInverse
