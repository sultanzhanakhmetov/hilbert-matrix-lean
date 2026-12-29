import HilbertPivotTaylor
import HilbertPivotRatio
import HilbertPivotLogBounds
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotSecondOrder
open HilbertPivotTaylor HilbertPivotRatio HilbertPivotLogBounds HilbertPivotGeometry HilbertTailFinal
  HilbertHalflineVector HilbertReciprocalCoercivity HilbertKernelRegularity PositiveDeterminantAsymptotic
set_option maxHeartbeats 1500000

theorem second_order (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    let u:=shifted a 0 (by norm_num)
    let T:=Ring.inverse (Khalf a α hα)
    let r:=kernel a 0-⟪u,T u⟫_ℝ
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    let N:=anchor α n
    |(positiveGram a α n).det/(positiveGram a α (n+1)).det-
          (1+r*ell N+r^2*(ell N)^2/2)|≤C/N^3 := by
  dsimp only
  let u:=shifted a 0 (by norm_num)
  let T:=Ring.inverse (Khalf a α hα)
  let r:=kernel a 0-⟪u,T u⟫_ℝ
  obtain ⟨C1,hC1,H1⟩:=actual_ratio a α ha hα
  obtain ⟨C2,hC2,H2⟩:=quadratic_expand a α ha hα
  refine ⟨C1+C2+r^2,by positivity,?_⟩
  filter_upwards [H1,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn hN
  let N:=anchor α n
  let ud:=shifted a (d N) (geometry_pivot N hN).1
  let J:=kernel a 0-⟪ud,T ud⟫_ℝ
  let F:=(positiveGram a α n).det/(positiveGram a α (n+1)).det
  have hp:0<N:=by dsimp [N];linarith
  have hEll:=ell_bounds N hN
  have hEll0 : 0≤ell N:= (by positivity : 0≤1/(2*N)).trans hEll.1
  have hd2 : d N≤1/N:=hEll.2.2.2.trans hEll.2.1
  have hd1 : d N≤1:=(geometry_pivot N hN).2.1
  have Hquad := H2 (d N) hEll.2.2.1 hd1
  change |J-(r+r^2*d N)|≤C2*(d N)^2 at Hquad
  have Hratio:=Hn hN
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
  exact (add_le_add Hratio (mul_le_mul hEll.2.1 HE (abs_nonneg _) (by positivity))).trans_eq (by ring)

#print axioms second_order
end HilbertPivotSecondOrder
