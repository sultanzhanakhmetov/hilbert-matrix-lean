import HilbertCriticalTail
import HilbertCriticalOmitted5
import HilbertTailSquareSchur
import CenteredGreenSquareOperator
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalSquareTail
open HilbertOmittedTailOps HilbertRetainedTailOps HilbertRetainedTail HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertRetainedOperatorEntry HilbertWFlat GreenSmoothFunctional HilbertWTailCombined HilbertTailFinal HilbertGreenTailOps HilbertCriticalRetained HilbertCriticalOmitted5 HilbertTailSquareSchur HilbertTailCompression CenteredGreenSquareOperator
open HilbertWOmittedBound HilbertWOmittedScale HilbertOmittedUnclipped
set_option maxHeartbeats 1500000

theorem retained_square_ops (α:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤10*Real.pi*C/(n:ℝ)^2 ∧ ‖B‖≤10*Real.pi*C/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=residual 0 α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)^2*residual 0 α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_residual_bound_crit α hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn b hb hbN
  let N:=X α n
  have hN:1≤N:=X_ge α hα n hn
  obtain ⟨A,B,hA,hB,HA,HB⟩:=tail_ops2 N b (C/(n:ℝ)^2) hN hb hbN (by positivity) _ Hn
  exact ⟨A,B,hA.trans_eq (by ring),hB.trans_eq (by ring),HA,HB⟩

theorem omitted_square_ops (α:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=smoothOp α hα (Uomit 0 (ρ n)) (lp.single 2 (n+j) 1) (n+i)) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)^2*A (lp.single 2 j 1) i) := by
  obtain ⟨C,hC,H⟩:=omitted_unclipped5_crit α hα 2
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with n Hn b hb hbN
  let A0:=smoothOp α hα (Uomit 0 (ρ n))
  obtain ⟨B0,hA0,hB0,HB0⟩:=Hn (Real.log b)
  let A:=tail n A0
  let B:=tail n B0
  have HA(i j:ℕ):A (lp.single 2 j 1) i=A0 (lp.single 2 (n+j) 1) (n+i):=tail_entry n A0 i j
  refine ⟨A,B,(tail_norm n A0).trans (hA0.trans_eq (by simp only [inv_pow,div_eq_mul_inv])),
    (tail_norm n B0).trans (hB0.trans_eq (by simp only [inv_pow,div_eq_mul_inv])),HA,?_⟩
  intro i j
  unfold B
  rw [tail_entry,HB0,HilbertOmittedTailOps.full_tail_weight α b n i hb hbN,HilbertOmittedTailOps.full_tail_weight α b n j hb hbN,HA]

theorem green_square_ops (α:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=CenteredGreenErrorRow.error α hα (n+i) (n+j)) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) (X α n-1/2) i/weight (X α n) (X α n-1/2) j)^2*CenteredGreenErrorRow.error α hα (n+i) (n+j)) := by
  obtain ⟨J,HJ⟩:=centered_square_error_ops α hα
  let C:=1+256*|CenteredGreenTail.δ α|
  refine ⟨C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℕ)] with n hnJ hn
  let N:=X α n
  have hnR:(1:ℝ)≤n:=by exact_mod_cast hn
  have hNn:(n:ℝ)≤N:=by dsimp [N,X];linarith
  have hN:1≤N:=hnR.trans hNn
  have hb:0<N-1/2:=by linarith
  obtain ⟨A,B,hA,hB,HA,HB⟩:=HJ n hnJ
  have HC:256*|CenteredGreenTail.δ α|/N^2≤C/(n:ℝ)^2:=by
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)) hNn 2)).trans
      (div_le_div_of_nonneg_right (by dsimp [C];linarith [abs_nonneg (CenteredGreenTail.δ α)]) (by positivity))
  refine ⟨A,B,hA.trans HC,hB.trans HC,HA,?_⟩
  intro i j
  rw [HB]
  change (CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+i))/CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+j)))^2*_=_
  have Hweight (k:ℕ) : CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+k))=weight N (N-1/2) k :=
    weight_ident α n k hb (by positivity)
  rw [Hweight i,Hweight j]

theorem square_tail_lemma (α:ℝ) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    ∃ A B:Seq→L[ℝ] Seq, ‖A‖≤C/(anchor α n)^2 ∧ ‖B‖≤C/(anchor α n)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=Eentry 0 α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) (anchor α n) i/weight (X α n) (anchor α n) j)^2*Eentry 0 α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_square_ops α hα
  obtain ⟨D,hD,J⟩:=omitted_square_ops α hα
  obtain ⟨F,hF,G⟩:=green_square_ops α hα
  let K:=10*Real.pi*C+D+C0 0*F
  let M:=1+α/2
  have hc0:0≤C0 0:=by unfold C0;positivity
  have hK:0<K:=by dsimp [K];positivity
  have hM:1≤M:=by dsimp [M];linarith
  refine ⟨K*M^2,by positivity,?_⟩
  filter_upwards [H,J,G,eventually_ge_atTop (1:ℕ)] with n Hn Jn Gn hn
  let N:=X α n
  let b:=anchor α n
  have hN:1≤N:=X_ge α hα n hn
  have hb:0<b:=by dsimp [b,anchor];linarith
  have hbN:b≤N:=by dsimp [b,anchor];linarith
  obtain ⟨A0,B0,hA0,hB0,HA0,HB0⟩:=Hn b hb hbN
  obtain ⟨A1,B1,hA1,hB1,HA1,HB1⟩:=Jn b hb hbN
  obtain ⟨A2,B2,hA2,hB2,HA2,HB2⟩:=Gn
  let A:=A0+A1-C0 0 • A2
  let B:=B0+B1-C0 0 • B2
  have HA (i j:ℕ):A (lp.single 2 j 1) i=Eentry 0 α hα n i j := by
    unfold A
    simp only [ContinuousLinearMap.sub_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_add,Pi.add_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
    rw [HA0,HA1,HA2,Eentry_split 0 α hα n i j hn]
    unfold Werror HilbertRetainedTail.residual
    rw [Ukeep_split_entry_crit α hα n (n+i) (n+j)]
    ring
  have HB (i j:ℕ):B (lp.single 2 j 1) i=(weight N b i/weight N b j)^2*Eentry 0 α hα n i j := by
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
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add hA0 hA1)) (mul_le_mul_of_nonneg_left hA2 hc0)).trans_eq (by dsimp [K];ring)
  have HBrel:‖B‖≤K/(n:ℝ)^2:=by
    unfold B
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact (add_le_add ((norm_add_le _ _).trans (add_le_add hB0 hB1)) (mul_le_mul_of_nonneg_left hB2 hc0)).trans_eq (by dsimp [K];ring)
  have HnR:(1:ℝ)≤n:=by exact_mod_cast hn
  have hbn:b≤M*(n:ℝ):=by dsimp [b,anchor,M,X];nlinarith [mul_nonneg (show 0≤α/2 by linarith) (sub_nonneg.mpr HnR)]
  have Hconv:K/(n:ℝ)^2≤K*M^2/b^2:=by
    have HH:=pow_le_pow_left₀ hb.le hbn 2
    rw [mul_pow] at HH
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left HH hK.le]
  exact ⟨A,B,HArel.trans Hconv,HBrel.trans Hconv,HA,HB⟩

#print axioms square_tail_lemma
#print axioms retained_square_ops
#print axioms omitted_square_ops
#print axioms green_square_ops
end HilbertCriticalSquareTail
