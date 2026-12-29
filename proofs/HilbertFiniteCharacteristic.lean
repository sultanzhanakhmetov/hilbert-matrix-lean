import DualHahnFinite
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix HilbertOscillations DualHahnCore DualHahnFinite
namespace HilbertFiniteCharacteristic

theorem recurrence_residual (α y : ℝ) (n : ℕ) (hα : 0<α)
    (i : Fin (n+1)) :
    ((M (n+1) α-(y+1/4) • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)) *ᵥ
      (fun j => q α y j.val)) i =
      if i=Fin.last n then d α i * q α y (n+1) else 0 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [M_mulVec]
  dsimp only
  have hlast : i=Fin.last n ↔ ¬i.val+1 < n+1 := by
    constructor
    · intro h; subst i; simp
    · intro h; apply Fin.ext; simp; omega
  by_cases hi : 0 < i.val
  · rw [dif_pos hi]
    simp only [d, Fin.val_mk]
    have hp : i.val-1+1=i.val := by omega
    rw [hp, dif_pos i.isLt, Nat.cast_sub (by omega : 1 ≤ i.val)]
    push_cast
    have H := dual_hahn_recurrence α y i.val hi hα
    change ((i.val:ℝ)+1)*((i.val:ℝ)+α)*(q α y i.val-q α y (i.val+1)) +
      (i.val:ℝ)*((i.val:ℝ)+α-1)*(q α y i.val-q α y (i.val-1)) =
        (y+1/4)*q α y i.val at H
    by_cases hb : i.val+1 < n+1
    · rw [dif_pos hb, if_neg (by simpa [hlast] using hb)]
      linarith [H]
    · rw [dif_neg hb, if_pos (hlast.mpr hb)]
      have he : i.val+1=n+1 := by have hh := i.isLt; omega
      have hq : q α y (n+1)=q α y (i.val+1) := congrArg (q α y) he.symm
      rw [hq]
      linarith [H]
  · have hz : i.val=0 := by omega
    rw [dif_neg hi, sub_zero]
    simp only [d]
    have H := dual_hahn_zero α y hα
    by_cases hb : i.val+1 < n+1
    · rw [dif_pos hb, if_neg (by simpa [hlast] using hb)]
      simp [hz] at *
      linarith
    · rw [dif_neg hb, if_pos (hlast.mpr hb)]
      have he : n+1=1 := by have hh := i.isLt; omega
      rw [hz,he]
      simp at *
      linarith

theorem M_entry (n : ℕ) (α : ℝ) (i j : Fin n) :
    M n α i j =
      d α i * ((if i=j then 1 else 0) - if j.val=i.val+1 then 1 else 0) -
      if h : 0 < i.val then d α (⟨i.val-1,by omega⟩:Fin n) *
        ((if j.val=i.val-1 then 1 else 0) - if i=j then 1 else 0) else 0 := by
  let e : Fin n → ℝ := fun k => if k=j then 1 else 0
  have E : (M n α *ᵥ e) i = M n α i j := by
    change (∑ k, M n α i k * (if k=j then 1 else 0)) = _
    simp
  rw [← E,M_mulVec]
  dsimp [e]
  by_cases hi : 0 < i.val
  · rw [dif_pos hi, dif_pos hi]
    have hp : i.val-1+1=i.val := by omega
    rw [hp,dif_pos i.isLt]
    simp only [Fin.mk_val]
    have H : ((⟨i.val-1,by omega⟩:Fin n)=j) ↔ j.val=i.val-1 := by
      simp [Fin.ext_iff,eq_comm]
    rw [if_congr H rfl rfl]
    by_cases hj : i.val+1 < n
    · rw [dif_pos hj]
      congr 2
      simp [Fin.ext_iff,eq_comm]
    · rw [dif_neg hj]
      have HJ : j.val≠i.val+1 := by have hjlt := j.isLt; omega
      simp [HJ]
  · rw [dif_neg hi, dif_neg hi]
    by_cases hj : i.val+1 < n
    · rw [dif_pos hj]
      congr 2
      simp [Fin.ext_iff,eq_comm]
    · rw [dif_neg hj]
      have HJ : j.val≠i.val+1 := by have hjlt := j.isLt; omega
      simp [HJ]

theorem det_difference (n : ℕ) : (difference n).det=1 := by
  have H : (difference n).BlockTriangular id := by
    intro i j h
    have hn : j.val < i.val := h
    simp [difference,shift,Matrix.one_apply,show i≠j by intro he; subst j; omega,
      show j.val≠i.val+1 by omega]
  rw [Matrix.det_of_upperTriangular H]
  simp [difference,shift,Matrix.one_apply]

theorem det_M (n : ℕ) (α : ℝ) : (M n α).det=∏ i : Fin n, d α i := by
  rw [M,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,det_difference,Matrix.det_diagonal]
  ring


/-- Exact characteristic determinant of the Dirichlet compression. -/
theorem characteristic_det (α y : ℝ) (hα : 0<α) (n : ℕ) :
    (M n α-(y+1/4) • (1:Matrix (Fin n) (Fin n) ℝ)).det =
      (∏ i : Fin n, d α i) * q α y n := by
  cases n with
  | zero => simp [q_zero]
  | succ n =>
    let A := M (n+1) α-(y+1/4) • (1:Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    let u : Fin (n+1) → ℝ := fun i => q α y i.val
    let C := A.updateCol 0 (A *ᵥ u)
    have hc : C.det = A.det := by
      have H := Matrix.det_updateCol_sum A 0 u
      have E : (fun k => ∑ i, u i • A k i) = A *ᵥ u := by
        ext k
        simp only [Matrix.mulVec, dotProduct, smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [E] at H
      simpa [C,u,q_zero] using H
    have CE (i : Fin (n+1)) : C i 0 =
        if i=Fin.last n then d α i * q α y (n+1) else 0 := by
      simpa [C,A,u] using recurrence_residual α y n hα i
    have subC : C.submatrix (Fin.last n).succAbove Fin.succ =
        A.submatrix Fin.castSucc Fin.succ := by
      ext i j
      simp [C, Matrix.submatrix, Matrix.updateCol_apply, Fin.succ_ne_zero]
    let B : Matrix (Fin n) (Fin n) ℝ := A.submatrix Fin.castSucc Fin.succ
    have Eoff (i j : Fin n) (hij : i ≤ j) :
        B i j = if i=j then -d α i.castSucc else 0 := by
      have hn : i.castSucc ≠ j.succ := by intro H; have hh := congrArg Fin.val H; simp at hh; omega
      have hv : i.val ≤ j.val := hij
      dsimp [B,A,Matrix.submatrix]
      rw [Matrix.one_apply_ne hn, mul_zero, sub_zero, M_entry]
      simp only [Fin.coe_castSucc,Fin.val_succ,hn,if_false,zero_sub]
      have hpred : ¬j.val+1=i.val-1 := by omega
      simp only [hpred,if_false,sub_self,mul_zero,dite_eq_ite,ite_self,sub_zero]
      by_cases hi : 0 < i.val <;> simp [hi,hpred,hn]
      all_goals
        by_cases H : i=j
        · subst j; simp
        · have Hval : j.val≠i.val := fun hh => H (Fin.ext hh.symm)
          simp [H,Hval,hpred]
    have hB : B.BlockTriangular OrderDual.toDual := by
      intro i j hij
      have H : i < j := hij
      rw [Eoff i j H.le,if_neg H.ne]
    have detB : B.det=∏ i : Fin n, -d α i.castSucc := by
      rw [Matrix.det_of_lowerTriangular B hB]
      apply Finset.prod_congr rfl
      intro i _
      simp [Eoff i i le_rfl]
    change A.det=_
    rw [← hc,Matrix.det_succ_column_zero]
    rw [Finset.sum_eq_single (Fin.last n)]
    · rw [CE,if_pos rfl,subC]
      change (-1:ℝ)^n * (d α (Fin.last n)*q α y (n+1))*B.det=_
      rw [detB]
      have HP : (∏ i : Fin n, -d α i.castSucc) = (-1:ℝ)^n * ∏ i : Fin n, d α i.castSucc := by
        calc
          _ = ∏ i : Fin n, (-1:ℝ)*d α i.castSucc := by
            apply Finset.prod_congr rfl; intro i _; ring
          _ = _ := by rw [Finset.prod_mul_distrib]; simp
      rw [HP,Fin.prod_univ_castSucc]
      have H : (-1:ℝ)^n * (-1)^n=1 := by rw [← mul_pow]; norm_num
      calc
        _ = ((-1:ℝ)^n * (-1)^n) * ((∏ i : Fin n, d α i.castSucc)* d α (Fin.last n)*q α y (n+1)) := by ring
        _ = _ := by rw [H,one_mul]
    · intro i _ hi
      rw [CE,if_neg hi,mul_zero,zero_mul]
    · simp

theorem green_characteristic (α y : ℝ) (hα : 0<α) (n : ℕ) :
    ((1:Matrix (Fin n) (Fin n) ℝ)-(y+1/4) • R n α).det=q α y n := by
  have HM : (M n α).det * (R n α).det=1 := by
    rw [← Matrix.det_mul,M_mul_R n α hα,Matrix.det_one]
  have H : (M n α-(y+1/4) • (1:Matrix (Fin n) (Fin n) ℝ))*R n α =
      1-(y+1/4) • R n α := by
    rw [Matrix.sub_mul,Matrix.smul_mul,Matrix.one_mul,M_mul_R n α hα]
  rw [← H,Matrix.det_mul,characteristic_det α y hα n,← det_M]
  calc
    _ = ((M n α).det*(R n α).det)*q α y n := by ring
    _ = _ := by rw [HM,one_mul]

#print axioms recurrence_residual
#print axioms M_entry
#print axioms det_M
#print axioms characteristic_det
#print axioms green_characteristic
end HilbertFiniteCharacteristic
