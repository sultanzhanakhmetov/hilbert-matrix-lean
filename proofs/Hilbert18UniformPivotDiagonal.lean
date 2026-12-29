import Hilbert18UniformTail1
import Hilbert18UniformExpInverse
import HilbertCriticalPivotPairing
import HilbertCriticalPivotBase
import HilbertPivotRatio
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformPivotDiagonal
open HilbertPivotPairing HilbertPivotDiagonal HilbertPositivePivot HilbertHalflineVector HilbertHalflinePair HilbertPivotGeometry HilbertActualTailPivot HilbertActualTailOperator HilbertTailPivot HilbertTailCompression HilbertTailFinal HilbertReciprocalCoercivity CoerciveCompression HilbertTailSchurEstimate HilbertKernelRegularity PositiveDeterminantAsymptotic LogEmbeddingHilbert HilbertPivotRatio HilbertCriticalPivotPairing HilbertCriticalPivotBase HilbertCriticalTail HilbertCriticalCoercivity
set_option maxHeartbeats 1500000
open Hilbert18UniformTail1 Hilbert18UniformExpInverse
theorem pivot_diagonal_uniform (Pmax α : ℝ) (hmax:0≤Pmax)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop, ∀ a∈Icc 0 Pmax, 1≤anchor α n →
    |Ktail a α hα n e0 0-(1+ell (anchor α n)*kernel a 0)|≤C/(anchor α n)^3 := by
  obtain ⟨C,hC,H⟩:=tail_lemma_uniform Pmax α hmax hα
  obtain ⟨D,hD,HD⟩:=kernel_bound_uniform Pmax (1/4) hmax (by norm_num) (by norm_num)
  refine ⟨C+D,by positivity,?_⟩
  filter_upwards [H] with n Hn a ha hN
  have Hb:|kernel a 0|≤D:=by simpa using HD a ha 0
  let N:=anchor α n
  let X0:=HilbertActualWaveError.X α n
  have hNp : 0<N:=by dsimp [N];linarith
  have hX : 0<X0:=by dsimp [N,anchor] at hNp;dsimp [X0];linarith
  obtain ⟨A,B,hA,hB,hdiag,hcol,HA,HB⟩:=Hn a ha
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
    _ ≤ C/N^3+(1/N^3)*D := add_le_add_left (mul_le_mul_of_nonneg_left Hb (by positivity)) _
    _ = _ := by ring



#print axioms pivot_diagonal_uniform
end Hilbert18UniformPivotDiagonal
