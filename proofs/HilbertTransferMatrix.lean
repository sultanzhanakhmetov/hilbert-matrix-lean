import HilbertBasisResidual

open Filter Set
open scoped Topology Matrix
namespace HilbertTransferMatrix
open HilbertBasisResidual HilbertTransferDefectBound HilbertInverseBasis HilbertAnalytic HilbertRealResidual
set_option maxHeartbeats 1000000

noncomputable def dplus (σ X : ℝ) := (X+1/2)^2-σ^2
noncomputable def dminus (σ X : ℝ) := (X-1/2)^2-σ^2
noncomputable def lam (a : ℝ) := a^2+1/4

noncomputable def U (b a X : ℝ) : Mat :=
  !![u false b a X,u true b a X;u false b a (X-1),u true b a (X-1)]

noncomputable def T (a σ X : ℝ) : Mat :=
  !![(dplus σ X+dminus σ X-lam a)/dplus σ X,-dminus σ X/dplus σ X;1,0]

noncomputable def defectRow (b a σ X : ℝ) : Mat :=
  !![residual false b σ X a/dplus σ X,residual true b σ X a/dplus σ X;0,0]

noncomputable def D (b a σ X : ℝ) : Mat :=
  !![transferEntry false b σ X 0 a,transferEntry true b σ X 0 a;
     transferEntry false b σ X 1 a,transferEntry true b σ X 1 a]

theorem log_next (b X : ℝ) (hb : 0<b) (hX : 0<X) :
    Real.log ((X+1)/b)=Real.log (X/b)+Real.log (1+1/X) := by
  rw [← Real.log_mul (div_ne_zero hX.ne' hb.ne') (by positivity)]
  congr 1
  field_simp

theorem U_next_eq (b a X : ℝ) (hb : 0<b) (hX : 0<X) :
    U b a (X+1)=basis X (Real.log (X/b)) (Real.log (1+1/X)) a := by
  unfold U basis u
  rw [log_next b X hb hX,show X+1-1=X by ring]

theorem T_U_sub (b a σ X : ℝ) (hX : 2≤X) (hd : dplus σ X≠0) :
    T a σ X * U b a X - U b a (X+1)=defectRow b a σ X := by
  have HF := real_residual_eq b a σ X hX
  have HG := divided_residual_eq b a σ X hX
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [T,U,defectRow,HilbertTransferDefectBound.residual,Matrix.mul_apply,Fin.sum_univ_two,lam]
  · rw [HF,← dplus,← dminus]
    apply (eq_div_iff hd).2
    field_simp [hd]
    ring
  · rw [HG,← dplus,← dminus]
    apply (eq_div_iff hd).2
    field_simp [hd]
    ring

theorem D_eq (b a σ X : ℝ) :
    D b a σ X = inverseBasis X (Real.log (X/b)) (Real.log (1+1/X)) a * defectRow b a σ X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [D,defectRow,transferEntry,dplus,Matrix.mul_apply,Fin.sum_univ_two] <;> ring

theorem inverse_U_next (b a X : ℝ) (hb : 0<b) (hX : 1≤X)
    (ha : |a*Real.log (1+1/X)|≤1) :
    inverseBasis X (Real.log (X/b)) (Real.log (1+1/X)) a * U b a (X+1)=1 := by
  have hXp : 0<X := by linarith
  have hh : 0<Real.log (1+1/X) := (by positivity : 0<1/(X+1)).trans_le (log_step_bounds X hX).1
  rw [U_next_eq b a X hb hXp, inverseBasis_eq _ _ _ _ hXp hh ha]
  apply Matrix.nonsing_inv_mul
  rw [basis_det _ _ _ _ hXp]
  have hs : 0<Real.sinc (a*Real.log (1+1/X)) := lt_of_lt_of_le (by norm_num) (sinc_ge_half ha)
  apply IsUnit.mk0
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hh.ne' hs.ne')) (Real.sqrt_ne_zero'.mpr (by positivity))

theorem transfer_identity (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X) (hd : dplus σ X≠0)
    (ha : |a*Real.log (1+1/X)|≤1) :
    1+D b a σ X = inverseBasis X (Real.log (X/b)) (Real.log (1+1/X)) a * T a σ X * U b a X := by
  rw [D_eq,← T_U_sub b a σ X hX hd,mul_sub, inverse_U_next b a X hb (by linarith) ha,← mul_assoc]
  noncomm_ring

#print axioms T_U_sub
#print axioms D_eq
#print axioms inverse_U_next
#print axioms transfer_identity
end HilbertTransferMatrix
