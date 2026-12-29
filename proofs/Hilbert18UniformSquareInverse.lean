import Hilbert18UniformCoeff
import HilbertCriticalSquareInverse
import HilbertCriticalInverseWeight
import HilbertLogCommutatorSquareCheb
import HilbertWeightedCutoff5
import HilbertSquareInverseAlgebra
import HilbertSquareUnclipped
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformSquareInverse
open HilbertActualTailOperator HilbertTailInverseWeight HilbertReciprocalCoercivity HilbertTailFinal HilbertTailCompression HilbertLogCellPartition HilbertUnclippedWeight HilbertBoundedDiagonal HilbertWeightConjugation HilbertLogCommutatorOperator HilbertLogCommutatorCheb GreenSmoothFunctional GreenTraceShift ChebyshevCommutator CoerciveCompression HilbertActualInverseWeight HilbertCriticalCoercivity HilbertCriticalWFlat HilbertWFlat HilbertLogCommutatorSquareCheb HilbertWeightedCutoff5 HilbertSquareInverseAlgebra HilbertSquareUnclipped
set_option maxHeartbeats 1500000
local instance : Nontrivial Seq := ⟨⟨GreenTraceShift.w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [GreenTraceShift.w_apply] using HH⟩⟩

open Hilbert18UniformCoeff Hilbert18UniformCoercivity HilbertCriticalSquareInverse HilbertChebSecondSeries
theorem uniform_tail_comm2 (A α:ℝ) (hA:0≤A) (hα:1/2≤α) :
    ∃ C>0,∀ p∈Icc (0:ℝ) A,∀ n (hN:1≤anchor α n) L (hL:1≤L),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      let W:=truncWeight w hw L hL
      ‖d W (Ktail p α hα n)‖≤C ∧ ‖d W (d W (Ktail p α hα n))‖≤C := by
  obtain ⟨M,hM,HM⟩:=diag_dX_bounds α hα
  obtain ⟨S,hS,HS⟩:=m_coeff_uniform A hA
  let C:=1+M*S+(4*M^2+3*M)*S
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro p hp n hN L hL
  let S2:=∑' j,|a (m p) j| *((j:ℝ)+1)^2
  let S4:=∑' j,|a (m p) j| *((j:ℝ)+1)^4
  have hS4:=HS p hp
  have hSmooth:=m_smooth5_nonnegative A p hA hp
  have hsum4:=a_weighted5 _ hSmooth
  have hsum2:=weighted2_of_weighted4 (a (m p)) hsum4
  have hS2:S2≤S := by
    apply le_trans (b:=S4) ?_ hS4
    apply hsum2.tsum_le_tsum _ hsum4
    intro j
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hj:1≤(j:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) j]
    exact pow_le_pow_right₀ hj (by norm_num)
  dsimp only
  let w:=fun j:ℕ=>1+t (anchor α n) j
  let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
  let W:=truncWeight w hw L hL
  let D:=P α (Real.log (anchor α n)) (L-1) (by linarith)
  let Q:=smoothOp α hα (m p)
  have HH:=HM (tlog α (Real.log (anchor α n)) (L-1)) (L-1) (by linarith) (tlog_bound α _ _ (by linarith)) (tlog_lipschitz α _ _)
  change ‖d D (GreenChebyshev.X α hα)‖≤M ∧ ‖d D (d D (GreenChebyshev.X α hα))‖≤M at HH
  have H1:=d_smooth_bound α hα D M hM.le HH.1 (m p) (m_smooth_nonnegative p hp.1)
  have H2:=d2_smooth_bound α hα D M hM.le HH.1 HH.2 (m p) (a_weighted5 _ hSmooth)
  have Hcomm (F:Seq→L[ℝ] Seq):d W (tail n F)=tail n (d D F) := by
    have H:=tail_comm_generic F α n hN L hL
    change d W (tail n F)=tail n ((1+D)*F-F*(1+D)) at H
    rw [show (1+D)*F-F*(1+D)=d D F by unfold d;noncomm_ring] at H
    exact H
  have E:Ktail p α hα n=tail n Q:=by unfold Ktail Q;rw [full_smooth_nonnegative p α hp.1 hα]
  rw [E,Hcomm,Hcomm]
  have Hs2:=mul_le_mul_of_nonneg_left hS2 hM.le
  have Hs4:=mul_le_mul_of_nonneg_left hS4 (show 0≤4*M^2+3*M by positivity)
  exact ⟨(tail_norm n _).trans (H1.trans (by change M*S2≤C;dsimp [C];nlinarith [mul_nonneg (by positivity : 0≤4*M^2+3*M) hS])),
    (tail_norm n _).trans (H2.trans (by change (4*M^2+3*M)*S4≤C;dsimp [C];nlinarith [mul_nonneg hM.le hS]))⟩
theorem actual_square_inverse_uniform (A α:ℝ) (hA:0≤A) (hα:1/2≤α) :
    ∃ M>0,∀ p∈Icc (0:ℝ) A,∀ n (hN:1≤anchor α n),
      let w:=fun j:ℕ=>1+t (anchor α n) j
      let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
      IsUnit (Ktail p α hα n) ∧
      ∃ B:Seq→L[ℝ] Seq,‖B‖≤M ∧ ∀ x i,B x i=w i^2*Ring.inverse (Ktail p α hα n) (inverseWeight (fun j=>w j^2) (fun j=>by nlinarith [hw j]) x) i := by
  obtain ⟨c,hc,hc1,HT⟩:=coercivity_frequency_uniform A α hA hα
  obtain ⟨C,hC,HC⟩:=uniform_tail_comm2 A α hA hα
  let M:=c⁻¹
  refine ⟨M+3*M^2*C+2*M^3*C^2,by dsimp [M];positivity,?_⟩
  intro p hp n hN
  have Htail:=(HT p hp).1
  dsimp only
  let w:=fun j:ℕ=>1+t (anchor α n) j
  let hw:∀ j,1≤w j:=fun j=>by dsimp [w];linarith [node_nonneg (anchor α n) (by linarith) j]
  let Q:=Ktail p α hα n
  have hA:=coercive_unit _ c hc (Htail n)
  refine ⟨hA,?_⟩
  apply square_unclipped_exists (Ring.inverse Q) w hw _ (by dsimp [M];positivity)
  intro L hL
  have H:=HC p hp n hN L hL
  exact square_inverse_conjugate Q (Ring.inverse Q) (truncWeight w hw L hL) (truncInverse w hw L hL)
      (Ring.inverse_mul_cancel _ hA) (Ring.mul_inverse_cancel _ hA)
      (trunc_inverse_law w hw L hL) (trunc_inverse_norm w hw L hL) M C (by dsimp [M];positivity) hC.le
      (inverse_bound _ c hc (Htail n)) H.1 H.2

#print axioms uniform_tail_comm2
#print axioms actual_square_inverse_uniform
end Hilbert18UniformSquareInverse
