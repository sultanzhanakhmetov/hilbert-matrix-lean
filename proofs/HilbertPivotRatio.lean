import HilbertPivotPairing
import HilbertPivotDiagonal
import HilbertPositivePivot
import HilbertHalflineVector
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotRatio
open HilbertPivotPairing HilbertPivotDiagonal HilbertPositivePivot HilbertHalflineVector HilbertHalflinePair
  HilbertPivotGeometry HilbertActualTailPivot HilbertActualTailOperator HilbertTailPivot HilbertTailCompression HilbertTailFinal
  HilbertReciprocalCoercivity CoerciveCompression HilbertTailSchurEstimate HilbertKernelRegularity
  PositiveDeterminantAsymptotic LogEmbeddingHilbert
set_option maxHeartbeats 1500000

theorem actual_ratio (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop, ∀ hN:1≤anchor α n,
    let N:=anchor α n
    let u:=shifted a (d N) (geometry_pivot N hN).1
    |(positiveGram a α n).det/(positiveGram a α (n+1)).det-
      (1+ell N*(kernel a 0-⟪u,Ring.inverse (Khalf a α hα) u⟫_ℝ))|≤C/N^3 := by
  obtain ⟨C1,hC1,H1⟩:=actual_pairing a α ha hα
  obtain ⟨C2,hC2,H2⟩:=pivot_diagonal a α ha hα
  obtain ⟨B,hB,HB⟩:=shifted_norm a
  obtain ⟨c,hc,_,_,Hhalf⟩:=common_coercivity a α ha hα
  let M:=c⁻¹
  let C:=C1+C2+M*B^2
  have hM:0≤M:=by dsimp [M];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [H1,H2] with n Hn Hdiag hN
  dsimp only
  let N:=anchor α n
  let u:=shifted a (d N) (geometry_pivot N hN).1
  let z:=(shift 1).adjoint (Ktail a α hα n e0)
  let T:=Ring.inverse (Khalf a α hα)
  let J:=⟪u,T u⟫_ℝ
  let X0:=HilbertActualWaveError.X α n
  have hp:0<N:=by dsimp [N];linarith
  have hU:=shifted_ae a (d N) (geometry_pivot N hN).1
  obtain ⟨uH,q,HuH,Hq,Hpair⟩:=Hn hN
  have Eu : uH=u:=Lp.ext (HuH.trans hU.symm)
  rw [Eu] at Hq
  have EI := halfline_inner u (T u) (fun t=>plus a (t+d N)) q hU Hq.symm
  rw [← EI] at Hpair
  change |⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ-omega X0 0*J|≤C1/N^3 at Hpair
  have HuN : ‖u‖≤B := HB _ _
  have HT : ‖T‖≤M := inverse_bound _ c hc Hhalf
  have Htu : ‖T u‖≤M*B := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul HT HuN (norm_nonneg _) hM)
  have HJ : |J|≤M*B^2 := by
    have H:|⟪u,T u⟫_ℝ|≤‖u‖*‖T u‖:=by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u (T u)
    exact (H.trans (mul_le_mul HuN Htu (norm_nonneg _) hB.le)).trans_eq (by ring)
  have Hw : omega X0 0=w N := by unfold omega w X0 N anchor;push_cast;ring_nf
  have HG:|omega X0 0-ell N|≤1/N^3:=by rw [Hw];exact (geometry_pivot N hN).2.2.1
  have Hpair' : |⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ-ell N*J|≤(C1+M*B^2)/N^3 := by
    let v:=⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ
    change |v-ell N*J|≤_
    rw [show v-ell N*J=v-omega X0 0*J+(omega X0 0-ell N)*J by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add Hpair (mul_le_mul HG HJ (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have P:=actual_pivot a α ha hα n
  dsimp only at P
  have Heq : (positiveGram a α n).det/(positiveGram a α (n+1)).det =
      Ktail a α hα n e0 0-⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ := by
    rw [← inv_div,positive_ratio a α ha hα n,P.2,inv_inv]
  rw [Heq]
  change |Ktail a α hα n e0 0-⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ-(1+ell N*(kernel a 0-J))|≤C/N^3
  let v:=⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ
  rw [show Ktail a α hα n e0 0-v-(1+ell N*(kernel a 0-J))=
      (Ktail a α hα n e0 0-(1+ell N*kernel a 0))-(v-ell N*J) by ring]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (Hdiag hN) Hpair').trans_eq (by dsimp [C];ring)

#print axioms actual_ratio
end HilbertPivotRatio
