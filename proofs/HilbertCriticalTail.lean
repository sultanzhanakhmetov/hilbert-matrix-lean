import HilbertCriticalRetained
import HilbertTailFinal
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalTail
open HilbertOmittedTailOps HilbertRetainedTailOps HilbertRetainedTail HilbertActualWaveError HilbertTailSchurEstimate HilbertSchurTest HilbertRetainedOperatorEntry HilbertWFlat GreenSmoothFunctional HilbertWTailCombined HilbertTailFinal HilbertGreenTailOps HilbertCriticalRetained HilbertCriticalOmitted
set_option maxHeartbeats 1500000
theorem W_tail_ops_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      |Werror 0 α hα n 0 0|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=Werror 0 α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) b i/weight (X α n) b j)*Werror 0 α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_ops_crit α hα
  obtain ⟨D,hD,J⟩:=omitted_tail_ops_crit α hα
  let K := (1+10*Real.pi+Real.sqrt (10*Real.pi))*C+D
  have hK : 0<K := by dsimp [K];positivity
  refine ⟨K,hK,?_⟩
  filter_upwards [H,J,eventually_ge_atTop (1:ℕ)] with n Hn Jn hn b hb hbN
  obtain ⟨A0,B0,hA0,hB0,hdiag,hcol,HA0,HB0⟩:=Hn b hb hbN
  obtain ⟨A1,B1,hA1,hB1,hdiag1,hcol1,HA1,HB1⟩:=Jn b hb hbN
  let A := A0+A1
  let B := B0+B1
  have HE (i j:ℕ) : A (lp.single 2 j 1) i=Werror 0 α hα n i j := by
    dsimp [A,Werror]
    rw [HA0,HA1,Ukeep_split_entry_crit α hα n (n+i) (n+j)]
    unfold HilbertRetainedTail.residual
    ring
  have HF (i j:ℕ) : B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)*Werror 0 α hα n i j := by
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


theorem tail_lemma_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(anchor α n)^2 ∧ ‖B‖≤C/(anchor α n)^2 ∧
      |Eentry 0 α hα n 0 0|≤C*omega (X α n) 0/(anchor α n)^2 ∧
      weight (X α n) (anchor α n) 0 * ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(anchor α n)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=Eentry 0 α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) (anchor α n) i/weight (X α n) (anchor α n) j)*Eentry 0 α hα n i j) := by
  obtain ⟨C,hC,H⟩:=W_tail_ops_crit α hα
  obtain ⟨D,hD,J⟩:=green_tail_ops α hα
  let K := C+C0 0*D
  let M := 1+α/2
  have hc0 : 0≤C0 0 := by unfold C0;positivity
  have hK : 0<K := by dsimp [K];positivity
  have hM : 1≤M := by dsimp [M];linarith
  refine ⟨2*K*M^2,by positivity,?_⟩
  filter_upwards [H,J,eventually_ge_atTop (1:ℕ)] with n Hn Jn hn
  let N := X α n
  let b := anchor α n
  have hN : 1≤N := X_ge α hα n hn
  have hb : 0<b := by dsimp [b,anchor];linarith
  have hbN : b≤N := by dsimp [b,anchor];linarith
  obtain ⟨A0,B0,hA0,hB0,hd0,hc0',HA0,HB0⟩:=Hn b hb hbN
  obtain ⟨A1,B1,hA1,hB1,hd1,hc1,HA1,HB1⟩:=Jn
  let A := A0-C0 0 • A1
  let B := B0-C0 0 • B1
  have HA (i j:ℕ) : A (lp.single 2 j 1) i=Eentry 0 α hα n i j := by
    unfold A
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,HA0,HA1,Eentry_split 0 α hα n i j hn]
  have HB (i j:ℕ) : B (lp.single 2 j 1) i=(weight N b i/weight N b j)*Eentry 0 α hα n i j := by
    unfold B
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,HB0,HB1,Eentry_split 0 α hα n i j hn]
    dsimp [N,b,anchor]
    ring
  have HnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hbn : b≤M*(n:ℝ) := by dsimp [b,anchor,M,X];nlinarith [mul_nonneg (show 0≤α/2 by linarith) (sub_nonneg.mpr HnR)]
  have Hconv (s:ℝ) (hs : 0≤s) : K*s/(n:ℝ)^2≤K*M^2*s/b^2 := by
    have J := pow_le_pow_left₀ hb.le hbn 2
    rw [mul_pow] at J
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_left J (mul_nonneg hK.le hs)]
  have Hbase : weight N b 0≤2 := by
    change weight (X α n) (X α n-1/2) 0≤2
    rw [← weight_ident α n 0 hb (by positivity)]
    rw [Nat.add_zero]
    exact CenteredGreenWeightedColumn.base_weight_le N hN
  have H00 : ‖A‖≤K/(n:ℝ)^2 := by
    unfold A
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact (add_le_add hA0 (mul_le_mul_of_nonneg_left hA1 hc0)).trans_eq (by dsimp [K];ring)
  have H01 : ‖B‖≤K/(n:ℝ)^2 := by
    unfold B
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact (add_le_add hB0 (mul_le_mul_of_nonneg_left hB1 hc0)).trans_eq (by dsimp [K];ring)
  have Hd : |Eentry 0 α hα n 0 0|≤K*omega N 0/(n:ℝ)^2 := by
    rw [Eentry_split 0 α hα n 0 0 hn]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hc0]
    exact (add_le_add hd0 (mul_le_mul_of_nonneg_left hd1 hc0)).trans_eq (by dsimp [K];ring)
  have Hcol : ‖B (lp.single 2 0 1)‖≤K*sw N 0/(n:ℝ)^2 := by
    unfold B
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hc0]
    exact (add_le_add hc0' (mul_le_mul_of_nonneg_left hc1 hc0)).trans_eq (by dsimp [K];ring)
  have Hp : 0<N := by linarith
  refine ⟨A,B,?_,?_,?_,?_,HA,HB⟩
  · have J : K/(n:ℝ)^2≤K*M^2/b^2 := by simpa using Hconv 1 (by norm_num)
    change ‖A‖≤2*K*M^2/b^2
    exact H00.trans (J.trans (div_le_div_of_nonneg_right (by nlinarith [show 0≤K*M^2 by positivity]) (sq_nonneg _)))
  · have J : K/(n:ℝ)^2≤K*M^2/b^2 := by simpa using Hconv 1 (by norm_num)
    change ‖B‖≤2*K*M^2/b^2
    exact H01.trans (J.trans (div_le_div_of_nonneg_right (by nlinarith [show 0≤K*M^2 by positivity]) (sq_nonneg _)))
  · change |Eentry 0 α hα n 0 0|≤2*K*M^2*omega N 0/b^2
    exact Hd.trans ((Hconv _ (omega_pos N Hp 0).le).trans
      (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (show 0≤K*M^2 by positivity) (omega_pos N Hp 0).le]) (sq_nonneg _)))
  · calc
      _ ≤ 2*‖B (lp.single 2 0 1)‖ := mul_le_mul_of_nonneg_right Hbase (norm_nonneg _)
      _ ≤ 2*(K*sw N 0/(n:ℝ)^2) := mul_le_mul_of_nonneg_left Hcol (by norm_num)
      _ ≤ 2*(K*M^2*sw N 0/b^2) := mul_le_mul_of_nonneg_left (Hconv _ (sw_pos N Hp 0).le) (by norm_num)
      _ = _ := by dsimp [b];ring

#print axioms W_tail_ops_crit
#print axioms tail_lemma_crit
end HilbertCriticalTail
