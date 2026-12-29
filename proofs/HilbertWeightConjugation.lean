import HilbertLogCommutatorOperator
import ChebyshevCommutator
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertWeightConjugation
open HilbertBoundedDiagonal HilbertLogCommutatorOperator HilbertSchurTest ChebyshevCommutator
set_option maxHeartbeats 1000000

noncomputable def clip (L t : ℝ) : ℝ := min L (max 0 t)

theorem clip_nonneg (L t : ℝ) (hL : 0≤L) : 0≤clip L t := le_min hL (le_max_left _ _)

theorem clip_le (L t : ℝ) : clip L t≤L := min_le_left _ _

theorem max_lipschitz (x y : ℝ) : |max 0 x-max 0 y|≤|x-y| := by
  have E (t : ℝ) : max 0 t= -(min 0 (-t)) := by
    rcases le_total 0 t with h|h
    · rw [max_eq_right h,min_eq_right (by linarith : -t≤0),neg_neg]
    · rw [max_eq_left h,min_eq_left (by linarith : 0≤-t),neg_zero]
  rw [E x,E y,show -min 0 (-x)- -min 0 (-y)=-(min 0 (-x)-min 0 (-y)) by ring,abs_neg]
  have H := min_lipschitz 0 (-x) (-y)
  rw [show -x- -y=-(x-y) by ring,abs_neg] at H
  exact H

theorem clip_lipschitz (L x y : ℝ) : |clip L x-clip L y|≤|x-y| :=
  (min_lipschitz L (max 0 x) (max 0 y)).trans (max_lipschitz x y)

noncomputable def tlog (α b L : ℝ) (j : ℕ) : ℝ :=
  clip L (Real.log (CenteredGreenTail.X α j)-b)

theorem tlog_bound (α b L : ℝ) (hL : 0≤L) (j : ℕ) : |tlog α b L j|≤L := by
  unfold tlog
  rw [abs_of_nonneg (clip_nonneg L _ hL)]
  exact clip_le L _

theorem tlog_lipschitz (α b L : ℝ) (i j : ℕ) :
    |tlog α b L i-tlog α b L j|≤|Real.log (CenteredGreenTail.X α i)-Real.log (CenteredGreenTail.X α j)| := by
  unfold tlog
  have H := clip_lipschitz L (Real.log (CenteredGreenTail.X α i)-b) (Real.log (CenteredGreenTail.X α j)-b)
  convert H using 2 <;> ring

noncomputable def P (α b L : ℝ) (hL : 0≤L) : Seq→L[ℝ] Seq :=
  diagOp (tlog α b L) L hL (tlog_bound α b L hL)

noncomputable def invW (α b L : ℝ) (hL : 0≤L) : Seq→L[ℝ] Seq :=
  diagOp (fun j => (1+tlog α b L j)⁻¹) 1 (by norm_num)
    (by
      intro j
      have H := clip_nonneg L (Real.log (CenteredGreenTail.X α j)-b) hL
      change 0≤tlog α b L j at H
      have HH : 0<1+tlog α b L j := by linarith
      rw [abs_of_nonneg (inv_nonneg.mpr HH.le)]
      exact (inv_le_one₀ HH).2 (by linarith))

theorem invW_bound (α b L : ℝ) (hL : 0≤L) : ‖invW α b L hL‖≤1 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x=>by
    simpa [invW] using diagAct_bound (fun j => (1+tlog α b L j)⁻¹) 1 (by norm_num)
      (by
        intro j
        have H : 0≤tlog α b L j := clip_nonneg L _ hL
        have HH : 0<1+tlog α b L j := by linarith
        rw [abs_of_nonneg (inv_nonneg.mpr HH.le)]
        exact (inv_le_one₀ HH).2 (by linarith)) x)

theorem W_inv_eq (α b L : ℝ) (hL : 0≤L) :
    (1+P α b L hL)*invW α b L hL=(1:Seq→L[ℝ] Seq) := by
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext j
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    lp.coeFn_add,Pi.add_apply]
  unfold P invW
  simp only [diagOp_apply,ContinuousLinearMap.one_apply]
  have H : 0≤tlog α b L j := clip_nonneg L _ hL
  field_simp [show 1+tlog α b L j≠0 by linarith]

theorem conjugate_norm (A P J : Seq→L[ℝ] Seq) (hJ : ‖J‖≤1)
    (hPJ : (1+P)*J=1) :
    ‖(1+P)*A*J‖≤‖A‖+‖d P A‖ := by
  have E : (1+P)*A*J=A+d P A*J := by
    unfold d
    have HH := congrArg (fun B : Seq→L[ℝ] Seq => A*B) hPJ
    calc
      _ = A*((1+P)*J)+(P*A-A*P)*J := by noncomm_ring
      _ = _ := by rw [hPJ,mul_one]
  rw [E]
  calc
    _ ≤ ‖A‖+‖d P A*J‖ := norm_add_le _ _
    _ ≤ ‖A‖+‖d P A‖ := add_le_add_left ((norm_mul_le _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hJ)) _


#print axioms clip_lipschitz
#print axioms W_inv_eq
#print axioms conjugate_norm
end HilbertWeightConjugation
