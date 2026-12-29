import HilbertSpectralOperator
import HilbertBoundedDiagonal
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertUnclippedWeight
open HilbertBoundedDiagonal HilbertSchurTest
set_option maxHeartbeats 1000000

noncomputable def inverseWeight (w : ℕ→ℝ) (hw : ∀ j,1≤w j) : Seq→L[ℝ] Seq :=
  diagOp (fun j => (w j)⁻¹) 1 (by norm_num) (by
    intro j
    have H : 0<w j := by linarith [hw j]
    rw [abs_of_pos (inv_pos.mpr H)]
    exact (inv_le_one₀ H).2 (hw j))

noncomputable def truncWeight (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (L : ℝ) (hL : 1≤L) : Seq→L[ℝ] Seq :=
  diagOp (fun j=>min L (w j)) L (by linarith) (by
    intro j; rw [abs_of_nonneg (by have := hw j; exact le_min (by linarith) (by linarith))]
    exact min_le_left _ _)

noncomputable def truncInverse (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (L : ℝ) (hL : 1≤L) : Seq→L[ℝ] Seq :=
  inverseWeight (fun j=>min L (w j)) (fun j=>le_min hL (hw j))

theorem unclipped_exists (A : Seq→L[ℝ] Seq) (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (C : ℝ) (hC : 0≤C)
    (H : ∀ L (hL : 1≤L), ‖truncWeight w hw L hL*A*truncInverse w hw L hL‖≤C) :
    ∃ B : Seq→L[ℝ] Seq, ‖B‖≤C ∧ ∀ x i, B x i=w i*A (inverseWeight w hw x) i := by
  let D := inverseWeight w hw
  let F := fun x : Seq => fun i : ℕ=>w i*A (D x) i
  have finite_bound (x : Seq) (S : Finset ℕ) :
      ∑ i∈S,(F x i)^2≤C^2*‖x‖^2 := by
    let P := fun n : ℕ=>∑ j∈range n,lp.single 2 j (x j)
    have HP : Tendsto P atTop (𝓝 x) :=
      (lp.hasSum_single (by norm_num : (2:ℝ≥0∞)≠⊤) x).tendsto_sum_nat
    have Hn : ∀ n : ℕ,∑ i∈S,(F (P n) i)^2≤C^2*‖P n‖^2 := by
      intro n
      let L := 1+∑ j∈S∪range n,w j
      have hL : 1≤L := by dsimp [L]; exact le_add_of_nonneg_right (sum_nonneg (fun j hj=>(le_trans (by norm_num) (hw j))))
      have hLw (j : ℕ) (hj : j∈S∪range n) : w j≤L := by
        have H' := single_le_sum (f:=w) (fun j _=>show 0≤w j by linarith [hw j]) hj
        dsimp [L];linarith
      have HE : truncInverse w hw L hL (P n)=D (P n) := by
        unfold P D
        rw [map_sum,map_sum]
        apply sum_congr rfl
        intro j hj
        unfold truncInverse inverseWeight
        apply lp.ext
        funext i
        rw [diagOp_apply,diagOp_apply]
        by_cases h : i=j
        · subst i; simp only; rw [min_eq_right (hLw j (mem_union_right _ hj))]
        · simp [lp.single_apply,Pi.single_apply,h,Ne.symm h]
      let B := truncWeight w hw L hL*A*truncInverse w hw L hL
      have HF (i : ℕ) (hi : i∈S) : B (P n) i=F (P n) i := by
        unfold B F
        rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,HE]
        unfold truncWeight
        rw [diagOp_apply,min_eq_right (hLw i (mem_union_left _ hi))]
      have HB := ContinuousLinearMap.le_opNorm B (P n)
      have HB' : ‖B (P n)‖≤C*‖P n‖ := HB.trans (mul_le_mul_of_nonneg_right (H L hL) (norm_nonneg _))
      have Hsum := pow_le_pow_left₀ (norm_nonneg _) HB' 2
      rw [norm_sq,mul_pow] at Hsum
      calc
        _ = ∑ i∈S,(B (P n) i)^2 := by apply sum_congr rfl;intro i hi;rw [HF i hi]
        _ ≤ ∑' i,(B (P n) i)^2 := by
          have HH := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (B (P n))).summable
          exact (by simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using HH : Summable (fun i=>(B (P n) i)^2)).sum_le_tsum _ (fun _ _=>sq_nonneg _)
        _ ≤ _ := Hsum
    have HF' (i:ℕ) : Tendsto (fun n=>F (P n) i) atTop (𝓝 (F x i)) := by
      unfold F
      exact tendsto_const_nhds.mul ((HilbertSpectralOperator.coordinate i).continuous.continuousAt.tendsto.comp
        (A.continuous.continuousAt.tendsto.comp (D.continuous.continuousAt.tendsto.comp HP)))
    have HH : Tendsto (fun n=>∑ i∈S,(F (P n) i)^2) atTop (𝓝 (∑ i∈S,(F x i)^2)) :=
      tendsto_finset_sum _ (fun i _=>(HF' i).pow 2)
    exact le_of_tendsto_of_tendsto' HH (tendsto_const_nhds.mul (HP.norm.pow 2)) Hn
  have Hmem (x : Seq) : Memℓp (F x) 2 := mem_square (summable_of_sum_range_le (fun _=>sq_nonneg _)
    (c:=C^2*‖x‖^2) (fun n=>finite_bound x (range n)))
  let act (x : Seq) : Seq := ⟨F x,Hmem x⟩
  have act_norm (x : Seq) : ‖act x‖≤C*‖x‖ := by
    have HH : HasSum (fun i=>(F x i)^2) (‖act x‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
        lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (act x)
    have HE := le_of_tendsto_of_tendsto' HH.tendsto_sum_nat tendsto_const_nhds (fun n=>finite_bound x (range n))
    nlinarith [norm_nonneg (act x),mul_nonneg hC (norm_nonneg x)]
  let B : Seq→L[ℝ] Seq :=
    ({ toFun:=act
       map_add' := by intro x y; apply lp.ext;funext i;change F (x+y) i=F x i+F y i;unfold F;rw [map_add,map_add,lp.coeFn_add,Pi.add_apply];ring
       map_smul' := by intro c x; apply lp.ext;funext i;change F (c • x) i=c*F x i;unfold F;rw [map_smul,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul];ring } : Seq→ₗ[ℝ] Seq).mkContinuous C act_norm
  exact ⟨B,ContinuousLinearMap.opNorm_le_bound _ hC act_norm,fun _ _=>rfl⟩

#print axioms unclipped_exists
end HilbertUnclippedWeight
