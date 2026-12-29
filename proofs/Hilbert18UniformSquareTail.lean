import Hilbert18UniformRetained
import Hilbert18UniformOmittedTail
import HilbertCriticalSquareTail
import HilbertCriticalTail
import HilbertCriticalOmitted5
import HilbertTailSquareSchur
import CenteredGreenSquareOperator
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformSquareTail
open HilbertOmittedTailOps HilbertRetainedTailOps HilbertRetainedTail HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertRetainedOperatorEntry HilbertWFlat GreenSmoothFunctional HilbertWTailCombined HilbertTailFinal HilbertGreenTailOps HilbertCriticalRetained HilbertCriticalOmitted5 HilbertTailSquareSchur HilbertTailCompression CenteredGreenSquareOperator
open HilbertWOmittedBound HilbertWOmittedScale HilbertOmittedUnclipped
set_option maxHeartbeats 1500000

open Hilbert18UniformRetained Hilbert18UniformOmittedTail HilbertCriticalSquareTail Hilbert18EntryUniform
theorem retained_square_ops_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤10*Real.pi*C/(n:ℝ)^2 ∧ ‖B‖≤10*Real.pi*C/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=residual a α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)^2*residual a α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_residual_bound_uniform Pmax α hmax hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn a ha b hb hbN
  let N:=X α n
  have hN:1≤N:=X_ge α hα n hn
  obtain ⟨A,B,hA,hB,HA,HB⟩:=tail_ops2 N b (C/(n:ℝ)^2) hN hb hbN (by positivity) _ (Hn a ha)
  exact ⟨A,B,hA.trans_eq (by ring),hB.trans_eq (by ring),HA,HB⟩

theorem square_tail_lemma_uniform (Pmax α:ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤C/(anchor α n)^2 ∧ ‖B‖≤C/(anchor α n)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=Eentry a α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) (anchor α n) i/weight (X α n) (anchor α n) j)^2*Eentry a α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_square_ops_uniform Pmax α hmax hα
  obtain ⟨D,hD,J⟩:=omitted_square_ops_uniform Pmax α hmax hα
  obtain ⟨F,hF,G⟩:=green_square_ops α hα
  let K:=10*Real.pi*C+D+C0 Pmax*F
  let M:=1+α/2

  have hcP:0≤C0 Pmax:=by unfold C0;positivity
  have hK:0<K:=by dsimp [K];positivity
  have hM:1≤M:=by dsimp [M];linarith
  refine ⟨K*M^2,by positivity,?_⟩
  filter_upwards [H,J,G,eventually_ge_atTop (1:ℕ)] with n Hn Jn Gn hn a ha
  have hc0:0≤C0 a:=by unfold C0;positivity
  have hCa:C0 a≤C0 Pmax:=by unfold C0;linarith [pow_le_pow_left₀ ha.1 ha.2 2]
  let N:=X α n
  let b:=anchor α n
  have hN:1≤N:=X_ge α hα n hn
  have hb:0<b:=by dsimp [b,anchor];linarith
  have hbN:b≤N:=by dsimp [b,anchor];linarith
  obtain ⟨A0,B0,hA0,hB0,HA0,HB0⟩:=Hn a ha b hb hbN
  obtain ⟨A1,B1,hA1,hB1,HA1,HB1⟩:=Jn a ha b hb hbN
  obtain ⟨A2,B2,hA2,hB2,HA2,HB2⟩:=Gn
  let A:=A0+A1-C0 a • A2
  let B:=B0+B1-C0 a • B2
  have HA (i j:ℕ):A (lp.single 2 j 1) i=Eentry a α hα n i j := by
    unfold A
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    rw [HA0,HA1,HA2,Eentry_split a α hα n i j hn]
    unfold Werror HilbertRetainedTail.residual
    rw [Ukeep_split_entry_nonneg a α ha.1 hα n (n+i) (n+j)]
    ring
  have HB (i j:ℕ):B (lp.single 2 j 1) i=(weight N b i/weight N b j)^2*Eentry a α hα n i j := by
    rw [← HA i j]
    unfold B A
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    rw [HB0,HB1,HB2,HA0,HA2]
    dsimp [N,b,anchor]
    ring
  have HArel:‖A‖≤K/(n:ℝ)^2:=by
    unfold A
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add hA0 hA1)) (mul_le_mul_of_nonneg_left hA2 hc0)).trans (by dsimp [K]; rw [add_div,add_div]; apply add_le_add_left; calc
      _ ≤ C0 Pmax*(F/(n:ℝ)^2) := mul_le_mul_of_nonneg_right hCa (by positivity)
      _ = _ := by ring)
  have HBrel:‖B‖≤K/(n:ℝ)^2:=by
    unfold B
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add hB0 hB1)) (mul_le_mul_of_nonneg_left hB2 hc0)).trans (by dsimp [K]; rw [add_div,add_div]; apply add_le_add_left; calc
      _ ≤ C0 Pmax*(F/(n:ℝ)^2) := mul_le_mul_of_nonneg_right hCa (by positivity)
      _ = _ := by ring)
  have HnR:(1:ℝ)≤n:=by exact_mod_cast hn
  have hbn:b≤M*(n:ℝ):=by dsimp [b,anchor,M,X];nlinarith [mul_nonneg (show 0≤α/2 by linarith) (sub_nonneg.mpr HnR)]
  have Hconv:K/(n:ℝ)^2≤K*M^2/b^2:=by
    have HH:=pow_le_pow_left₀ hb.le hbn 2
    rw [mul_pow] at HH
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left HH hK.le]
  exact ⟨A,B,HArel.trans Hconv,HBrel.trans Hconv,HA,HB⟩


#print axioms retained_square_ops_uniform
#print axioms square_tail_lemma_uniform
end Hilbert18UniformSquareTail
