import HilbertPivotColumn
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotDiagonal
open HilbertActualTailOperator HilbertTailFinal HilbertTailSchurEstimate HilbertTailPivot HilbertPivotGeometry HilbertKernelRegularity
set_option maxHeartbeats 1000000

theorem pivot_diagonal (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop, 1≤anchor α n →
    |Ktail a α hα n e0 0-(1+ell (anchor α n)*kernel a 0)|≤C/(anchor α n)^3 := by
  obtain ⟨C,hC,H⟩:=tail_lemma a α ha hα
  refine ⟨C+|kernel a 0|,by positivity,?_⟩
  filter_upwards [H] with n Hn hN
  let N:=anchor α n
  let X0:=HilbertActualWaveError.X α n
  have hNp : 0<N:=by dsimp [N];linarith
  have hX : 0<X0:=by dsimp [N,anchor] at hNp;dsimp [X0];linarith
  obtain ⟨A,B,hA,hB,hdiag,hcol,HA,HB⟩:=Hn
  have E:=Eentry_sample a α hα n 0 0 hN
  rw [if_pos rfl,sub_self,← omega_equal α n 0,← sq,show sw X0 0^2=omega X0 0 from Real.sq_sqrt (omega_pos _ hX _).le] at E
  have Hw : omega X0 0=w N := by unfold omega w X0 N anchor;push_cast;ring_nf
  have HG: |omega X0 0-ell N|≤1/N^3 := by rw [Hw];exact (geometry_pivot N hN).2.2.1
  have Hω : omega X0 0≤1/N := by unfold omega; simp only [Nat.cast_zero,add_zero];apply one_div_le_one_div_of_le hNp;unfold N anchor X0;linarith
  have HE: |Eentry a α hα n 0 0|≤C/N^3 := by
    refine hdiag.trans ?_
    calc
      _ ≤ C*(1/N)/N^2 := by gcongr
      _ = _ := by field_simp [hNp.ne']
  have HH : Ktail a α hα n e0 0-(1+ell N*kernel a 0)=Eentry a α hα n 0 0+(omega X0 0-ell N)*kernel a 0 := by
    rw [E]
    unfold e0
    ring
  rw [HH]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  calc
    _ ≤ C/N^3+(1/N^3)*|kernel a 0| := add_le_add HE (mul_le_mul_of_nonneg_right HG (abs_nonneg _))
    _ = _ := by ring

#print axioms pivot_diagonal
end HilbertPivotDiagonal
