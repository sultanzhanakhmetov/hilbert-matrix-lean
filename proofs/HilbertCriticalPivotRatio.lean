import HilbertCriticalPivotPairing
import HilbertCriticalPivotBase
import HilbertPivotRatio
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalPivotRatio
open HilbertPivotPairing HilbertPivotDiagonal HilbertPositivePivot HilbertHalflineVector HilbertHalflinePair HilbertPivotGeometry HilbertActualTailPivot HilbertActualTailOperator HilbertTailPivot HilbertTailCompression HilbertTailFinal HilbertReciprocalCoercivity CoerciveCompression HilbertTailSchurEstimate HilbertKernelRegularity PositiveDeterminantAsymptotic LogEmbeddingHilbert HilbertPivotRatio HilbertCriticalPivotPairing HilbertCriticalPivotBase HilbertCriticalTail HilbertCriticalCoercivity
set_option maxHeartbeats 1500000
theorem pivot_diagonal_crit (α : ℝ)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop, 1≤anchor α n →
    |Ktail 0 α hα n e0 0-(1+ell (anchor α n)*kernel 0 0)|≤C/(anchor α n)^3 := by
  obtain ⟨C,hC,H⟩:=tail_lemma_crit α hα
  refine ⟨C+|kernel 0 0|,by positivity,?_⟩
  filter_upwards [H] with n Hn hN
  let N:=anchor α n
  let X0:=HilbertActualWaveError.X α n
  have hNp : 0<N:=by dsimp [N];linarith
  have hX : 0<X0:=by dsimp [N,anchor] at hNp;dsimp [X0];linarith
  obtain ⟨A,B,hA,hB,hdiag,hcol,HA,HB⟩:=Hn
  have E:=Eentry_sample 0 α hα n 0 0 hN
  rw [if_pos rfl,sub_self,← omega_equal α n 0,← sq,show sw X0 0^2=omega X0 0 from Real.sq_sqrt (omega_pos _ hX _).le] at E
  have Hw : omega X0 0=w N := by unfold omega w X0 N anchor;push_cast;ring_nf
  have HG: |omega X0 0-ell N|≤1/N^3 := by rw [Hw];exact (geometry_pivot N hN).2.2.1
  have Hω : omega X0 0≤1/N := by unfold omega; simp only [Nat.cast_zero,add_zero];apply one_div_le_one_div_of_le hNp;unfold N anchor X0;linarith
  have HE: |Eentry 0 α hα n 0 0|≤C/N^3 := by
    refine hdiag.trans ?_
    calc
      _ ≤ C*(1/N)/N^2 := by gcongr
      _ = _ := by field_simp [hNp.ne']
  have HH : Ktail 0 α hα n e0 0-(1+ell N*kernel 0 0)=Eentry 0 α hα n 0 0+(omega X0 0-ell N)*kernel 0 0 := by
    rw [E]
    unfold e0
    ring
  rw [HH]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ C/N^3+(1/N^3)*|kernel 0 0| := add_le_add HE (mul_le_mul_of_nonneg_right HG (abs_nonneg _))
    _ = _ := by ring


theorem actual_ratio_crit (α : ℝ)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop, ∀ hN:1≤anchor α n,
    let N:=anchor α n
    let u:=shifted 0 (d N) (geometry_pivot N hN).1
    |(positiveGram 0 α n).det/(positiveGram 0 α (n+1)).det-
      (1+ell N*(kernel 0 0-⟪u,Ring.inverse (Khalf 0 α hα) u⟫_ℝ))|≤C/N^3 := by
  obtain ⟨C1,hC1,H1⟩:=actual_pairing_crit α hα
  obtain ⟨C2,hC2,H2⟩:=pivot_diagonal_crit α hα
  obtain ⟨B,hB,HB⟩:=shifted_norm 0
  obtain ⟨c,hc,_,_,Hhalf⟩:=common_coercivity_crit α hα
  let M:=c⁻¹
  let C:=C1+C2+M*B^2
  have hM:0≤M:=by dsimp [M];positivity
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [H1,H2] with n Hn Hdiag hN
  dsimp only
  let N:=anchor α n
  let u:=shifted 0 (d N) (geometry_pivot N hN).1
  let z:=(shift 1).adjoint (Ktail 0 α hα n e0)
  let T:=Ring.inverse (Khalf 0 α hα)
  let J:=⟪u,T u⟫_ℝ
  let X0:=HilbertActualWaveError.X α n
  have hp:0<N:=by dsimp [N];linarith
  have hU:=shifted_ae 0 (d N) (geometry_pivot N hN).1
  obtain ⟨uH,q,HuH,Hq,Hpair⟩:=Hn hN
  have Eu : uH=u:=Lp.ext (HuH.trans hU.symm)
  rw [Eu] at Hq
  have EI := halfline_inner u (T u) (fun t=>plus 0 (t+d N)) q hU Hq.symm
  rw [← EI] at Hpair
  change |⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ-omega X0 0*J|≤C1/N^3 at Hpair
  have HuN : ‖u‖≤B := HB _ _
  have HT : ‖T‖≤M := inverse_bound _ c hc Hhalf
  have Htu : ‖T u‖≤M*B := (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul HT HuN (norm_nonneg _) hM)
  have HJ : |J|≤M*B^2 := by
    have H:|⟪u,T u⟫_ℝ|≤‖u‖*‖T u‖:=by simpa [Real.norm_eq_abs] using norm_inner_le_norm (𝕜:=ℝ) u (T u)
    exact (H.trans (mul_le_mul HuN Htu (norm_nonneg _) hB.le)).trans_eq (by ring)
  have Hw : omega X0 0=w N := by unfold omega w X0 N anchor;push_cast;ring_nf
  have HG:|omega X0 0-ell N|≤1/N^3:=by rw [Hw];exact (geometry_pivot N hN).2.2.1
  have Hpair' : |⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ-ell N*J|≤(C1+M*B^2)/N^3 := by
    let v:=⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ
    change |v-ell N*J|≤_
    rw [show v-ell N*J=v-omega X0 0*J+(omega X0 0-ell N)*J by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add Hpair (mul_le_mul HG HJ (abs_nonneg _) (by positivity))).trans_eq (by ring)
  have P:=actual_pivot_crit α hα n
  dsimp only at P
  have Heq : (positiveGram 0 α n).det/(positiveGram 0 α (n+1)).det =
      Ktail 0 α hα n e0 0-⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ := by
    rw [← inv_div,positive_ratio_crit α hα n,P.2,inv_inv]
  rw [Heq]
  change |Ktail 0 α hα n e0 0-⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ-(1+ell N*(kernel 0 0-J))|≤C/N^3
  let v:=⟪z,Ring.inverse (Ktail 0 α hα (n+1)) z⟫_ℝ
  rw [show Ktail 0 α hα n e0 0-v-(1+ell N*(kernel 0 0-J))=
      (Ktail 0 α hα n e0 0-(1+ell N*kernel 0 0))-(v-ell N*J) by ring]
  refine (abs_sub _ _).trans ?_
  exact (add_le_add (Hdiag hN) Hpair').trans_eq (by dsimp [C];ring)

#print axioms pivot_diagonal_crit
#print axioms actual_ratio_crit
end HilbertCriticalPivotRatio
