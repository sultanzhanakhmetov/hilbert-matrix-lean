import HilbertOmittedTailOps
open Filter Set
open scoped Topology ENNReal
namespace HilbertWTailCombined
open HilbertOmittedTailOps HilbertRetainedTailOps HilbertRetainedTail HilbertActualWaveError
  HilbertTailSchurEstimate HilbertSchurTest HilbertRetainedOperatorEntry HilbertWFlat GreenSmoothFunctional
set_option maxHeartbeats 1000000

noncomputable def Werror (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) : ℝ :=
  smoothOp α hα (Wspec a) (lp.single 2 (n+j) 1) (n+i)-
    sw (X α n) i*sw (X α n) j*kW a
      (HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j)

theorem W_tail_ops (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      |Werror a α hα n 0 0|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=Werror a α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) b i/weight (X α n) b j)*Werror a α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_ops a α ha hα
  obtain ⟨D,hD,J⟩:=omitted_tail_ops a α ha hα
  let K := (1+10*Real.pi+Real.sqrt (10*Real.pi))*C+D
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [H,J,eventually_ge_atTop (1:ℕ)] with n Hn Jn hn b hb hbN
  obtain ⟨A0,B0,hA0,hB0,hdiag,hcol,HA0,HB0⟩:=Hn b hb hbN
  obtain ⟨A1,B1,hA1,hB1,hdiag1,hcol1,HA1,HB1⟩:=Jn b hb hbN
  let A := A0+A1
  let B := B0+B1
  have HE (i j:ℕ) : A (lp.single 2 j 1) i=Werror a α hα n i j := by
    dsimp [A,Werror]
    rw [HA0,HA1,Ukeep_split_entry a α ha hα n (n+i) (n+j)]
    unfold HilbertRetainedTail.residual
    ring
  have HF (i j:ℕ) : B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)*Werror a α hα n i j := by
    rw [← HE i j]
    unfold B A
    simp only [ContinuousLinearMap.add_apply,lp.coeFn_add,Pi.add_apply]
    rw [HB0,HB1,HA0]
    ring
  have Hnorm : 10*Real.pi*C+D≤K := by
    dsimp [K]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (10*Real.pi)) hC.le]
  have Hdiag : C+D≤K := by
    dsimp [K]
    nlinarith [mul_nonneg (Real.sqrt_nonneg (10*Real.pi)) hC.le,Real.pi_pos]
  have Hcol : Real.sqrt (10*Real.pi)*C+D≤K := by
    dsimp [K]
    nlinarith [Real.pi_pos]
  have hN : 0<X α n := by linarith [X_ge α hα n hn]
  refine ⟨A,B,?_,?_,?_,?_,HE,HF⟩
  · exact (norm_add_le A0 A1).trans ((add_le_add hA0 hA1).trans
      (by rw [← add_div];exact div_le_div_of_nonneg_right Hnorm (by positivity)))
  · exact (norm_add_le B0 B1).trans ((add_le_add hB0 hB1).trans
      (by rw [← add_div];exact div_le_div_of_nonneg_right Hnorm (by positivity)))
  · rw [← HE 0 0]
    unfold A
    rw [ContinuousLinearMap.add_apply,lp.coeFn_add,Pi.add_apply,HA0]
    refine (abs_add_le _ _).trans ((add_le_add hdiag hdiag1).trans ?_)
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Hdiag (omega_pos _ hN _).le) (by positivity)
  · unfold B
    rw [ContinuousLinearMap.add_apply]
    refine (norm_add_le _ _).trans ((add_le_add hcol hcol1).trans ?_)
    rw [← add_div,← add_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right Hcol (sw_pos _ hN _).le) (by positivity)

#print axioms W_tail_ops
end HilbertWTailCombined
