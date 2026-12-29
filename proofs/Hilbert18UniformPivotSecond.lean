import Hilbert18UniformPivotRatio
import Hilbert18UniformExpInverse
import HilbertCriticalPositiveRate
import HilbertCriticalPivotTaylor
import HilbertCriticalPivotRatio
import HilbertPositiveRate
import HilbertCriticalGramPos
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformPivotSecond
open HilbertPivotTaylor HilbertPivotRatio HilbertPivotLogBounds HilbertPivotGeometry HilbertTailFinal HilbertHalflineVector HilbertReciprocalCoercivity HilbertKernelRegularity PositiveDeterminantAsymptotic HilbertPivotSecondOrder HilbertPositivePivot HilbertAnalytic HilbertPivotLogStep HilbertPivotTelescope HilbertAnchorLog HilbertStatement ReferenceLinearTrace HilbertPositiveLogRate HilbertPositiveRate HilbertCriticalPivotTaylor HilbertCriticalPivotRatio HilbertCriticalGramPos HilbertCriticalPositiveLimit HilbertCriticalConstants
set_option maxHeartbeats 1500000
open Hilbert18UniformPivotRatio Hilbert18UniformShiftTaylor Hilbert18UniformExpInverse Hilbert18UniformCoercivity CoerciveCompression LogEmbeddingHilbert

noncomputable def pivotR (a α:ℝ) (hα:1/2≤α) : ℝ :=
  kernel a 0-⟪shifted a 0 (by norm_num),Ring.inverse (Khalf a α hα) (shifted a 0 (by norm_num))⟫_ℝ

theorem pivotR_bound (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ a∈Icc 0 Pmax,|pivotR a α hα|≤C := by
  obtain ⟨K,hK,HK⟩:=kernel_bound_uniform Pmax (1/4) hmax (by norm_num) (by norm_num)
  obtain ⟨U,hU,HU⟩:=vector_norm_uniform Pmax hmax
  obtain ⟨c,hc,_,HT⟩:=coercivity_frequency_uniform Pmax α hmax hα
  refine ⟨K+c⁻¹*U^2,by positivity,?_⟩
  intro a ha
  let u:=shifted a 0 (by norm_num)
  let T:=Ring.inverse (Khalf a α hα)
  have H1:|kernel a 0|≤K:=by simpa using HK a ha 0
  have H2:‖u‖≤U:=(HU a ha).1 0 (by norm_num)
  have H3:‖T‖≤c⁻¹:=inverse_bound _ c hc (HT a ha).2
  have H4:‖T u‖≤c⁻¹*U:=(ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul H3 H2 (norm_nonneg _) (by positivity))
  have H5:|⟪u,T u⟫_ℝ|≤‖u‖*‖T u‖:=by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u (T u)
  exact (abs_sub _ _).trans (add_le_add H1 (H5.trans ((mul_le_mul H2 H4 (norm_nonneg _) hU.le).trans_eq (by ring))))

theorem second_order_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,
    let N:=anchor α n
    let r:=pivotR a α hα
    |(positiveGram a α n).det/(positiveGram a α (n+1)).det-(1+r*ell N+r^2*(ell N)^2/2)|≤C/N^3 := by
  obtain ⟨C1,hC1,H1⟩:=actual_ratio_uniform Pmax α hmax hα
  obtain ⟨C2,hC2,H2⟩:=quadratic_expand_uniform Pmax α hmax hα
  obtain ⟨R,hR,HR⟩:=pivotR_bound Pmax α hmax hα
  refine ⟨C1+C2+R^2,by positivity,?_⟩
  filter_upwards [H1,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn hN a ha
  dsimp only
  let T:=Ring.inverse (Khalf a α hα)
  let r:=pivotR a α hα
  have hr2:r^2≤R^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) (HR a ha) 2
  let N:=anchor α n
  let ud:=shifted a (d N) (geometry_pivot N hN).1
  let J:=kernel a 0-⟪ud,T ud⟫_ℝ
  let F:=(positiveGram a α n).det/(positiveGram a α (n+1)).det
  have hp:0<N:=by dsimp [N];linarith
  have hEll:=ell_bounds N hN
  have hEll0 : 0≤ell N:= (by positivity : 0≤1/(2*N)).trans hEll.1
  have hd2 : d N≤1/N:=hEll.2.2.2.trans hEll.2.1
  have hd1 : d N≤1:=(geometry_pivot N hN).2.1
  have Hquad := H2 a ha (d N) hEll.2.2.1 hd1
  change |J-(r+r^2*d N)|≤C2*(d N)^2 at Hquad
  have Hratio:=Hn a ha hN
  change |F-(1+ell N*J)|≤C1/N^3 at Hratio
  have Hgeo := (geometry_pivot N hN).2.2.2
  have HE : |J-(r+r^2*ell N/2)|≤(C2+r^2)/N^2 := by
    rw [show J-(r+r^2*ell N/2)=J-(r+r^2*d N)+r^2*(d N-ell N/2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg r)]
    have Hquad' : |J-(r+r^2*d N)|≤C2/N^2 :=
      Hquad.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hEll.2.2.1 hd2 2) hC2.le).trans_eq (by ring))
    exact (add_le_add Hquad' (mul_le_mul_of_nonneg_left Hgeo (sq_nonneg r))).trans_eq (by ring)
  change |F-(1+r*ell N+r^2*(ell N)^2/2)|≤_
  rw [show F-(1+r*ell N+r^2*(ell N)^2/2)=F-(1+ell N*J)+ell N*(J-(r+r^2*ell N/2)) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hEll0]
  refine (add_le_add Hratio (mul_le_mul hEll.2.1 HE (abs_nonneg _) (by positivity))).trans ?_
  calc
    _ = (C1+C2+r^2)/N^3:=by ring
    _ ≤ _:=div_le_div_of_nonneg_right (by linarith) (by positivity)



#print axioms pivotR_bound
#print axioms second_order_uniform
end Hilbert18UniformPivotSecond
