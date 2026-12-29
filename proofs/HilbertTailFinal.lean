import HilbertWTailCombined
import HilbertGreenTailOps
open Filter Set
open scoped Topology ENNReal
namespace HilbertTailFinal
open HilbertWTailCombined HilbertGreenTailOps HilbertRetainedTail HilbertActualWaveError
  HilbertTailSchurEstimate HilbertWFlat HilbertSchurTest GreenSmoothFunctional
set_option maxHeartbeats 1000000

noncomputable def anchor (α : ℝ) (n : ℕ) := X α n-1/2
noncomputable def k (a t : ℝ) := kW a t-C0 a*Real.exp (-|t|/2)
noncomputable def Kentry (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) : ℝ :=
  (if i=j then 1 else 0)-C0 a*GreenTraceShift.greenOp α hα (lp.single 2 (n+j) 1) (n+i)+
    smoothOp α hα (Wspec a) (lp.single 2 (n+j) 1) (n+i)

noncomputable def Eentry (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) : ℝ :=
  Kentry a α hα n i j-(if i=j then 1 else 0)-
    sw (X α n) i*sw (X α n) j*k a
      (HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j)

theorem green_leading (α : ℝ) (hα : 1/2≤α) (n i j : ℕ) (hn : 1≤n) :
    sw (X α n) i*sw (X α n) j*
      Real.exp (-|HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j|/2)=
      1/CenteredGreenTail.X α (max (n+i) (n+j)) := by
  let N := X α n
  have hN : 0<N := by linarith [X_ge α hα n hn]
  have hi : 0<N+i := by positivity
  have hj : 0<N+j := by positivity
  unfold sw omega HilbertLogRowSum.left
  rw [← Real.sqrt_mul (by positivity : 0≤1/(N+i))]
  rcases le_total i j with h|h
  · have H := CenteredGreenKernel.leading_kernel (N+i) (N+j) 1 hi hj (by norm_num)
      (add_le_add_left (Nat.cast_le.mpr h) _)
    rw [max_eq_right (by omega : n+i≤n+j)]
    change _=1/X α (n+j)
    rw [X_add]
    simpa using H
  · have H := CenteredGreenKernel.leading_kernel (N+j) (N+i) 1 hj hi (by norm_num)
      (add_le_add_left (Nat.cast_le.mpr h) _)
    rw [max_eq_left (by omega : n+j≤n+i)]
    change _=1/X α (n+i)
    rw [X_add,abs_sub_comm (Real.log (N+i)),mul_comm (1/(N+i))]
    simpa using H

theorem Eentry_split (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) (hn : 1≤n) :
    Eentry a α hα n i j = Werror a α hα n i j-C0 a*CenteredGreenErrorRow.error α hα (n+i) (n+j) := by
  unfold Eentry Kentry k Werror CenteredGreenErrorRow.error
  have H := green_leading α hα n i j hn
  linear_combination (C0 a)*H

theorem tail_lemma (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(anchor α n)^2 ∧ ‖B‖≤C/(anchor α n)^2 ∧
      |Eentry a α hα n 0 0|≤C*omega (X α n) 0/(anchor α n)^2 ∧
      weight (X α n) (anchor α n) 0 * ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(anchor α n)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=Eentry a α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) (anchor α n) i/weight (X α n) (anchor α n) j)*Eentry a α hα n i j) := by
  obtain ⟨C,hC,H⟩:=W_tail_ops a α ha hα
  obtain ⟨D,hD,J⟩:=green_tail_ops α hα
  let K := C+C0 a*D
  let M := 1+α/2
  have hc0 : 0≤C0 a := by unfold C0;positivity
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
  let A := A0-C0 a • A1
  let B := B0-C0 a • B1
  have HA (i j:ℕ) : A (lp.single 2 j 1) i=Eentry a α hα n i j := by
    unfold A
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,HA0,HA1,Eentry_split a α hα n i j hn]
  have HB (i j:ℕ) : B (lp.single 2 j 1) i=(weight N b i/weight N b j)*Eentry a α hα n i j := by
    unfold B
    rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,lp.coeFn_sub,Pi.sub_apply,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,HB0,HB1,Eentry_split a α hα n i j hn]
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
  have Hd : |Eentry a α hα n 0 0|≤K*omega N 0/(n:ℝ)^2 := by
    rw [Eentry_split a α hα n 0 0 hn]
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
  · change |Eentry a α hα n 0 0|≤2*K*M^2*omega N 0/b^2
    exact Hd.trans ((Hconv _ (omega_pos N Hp 0).le).trans
      (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg (show 0≤K*M^2 by positivity) (omega_pos N Hp 0).le]) (sq_nonneg _)))
  · calc
      _ ≤ 2*‖B (lp.single 2 0 1)‖ := mul_le_mul_of_nonneg_right Hbase (norm_nonneg _)
      _ ≤ 2*(K*sw N 0/(n:ℝ)^2) := mul_le_mul_of_nonneg_left Hcol (by norm_num)
      _ ≤ 2*(K*M^2*sw N 0/b^2) := mul_le_mul_of_nonneg_left (Hconv _ (sw_pos N Hp 0).le) (by norm_num)
      _ = _ := by dsimp [b];ring

#print axioms Eentry_split
#print axioms tail_lemma
end HilbertTailFinal
