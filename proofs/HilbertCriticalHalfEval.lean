import HilbertCriticalHalfWave
import HilbertCriticalLocalHalf
import HilbertEvaluationBound
import HilbertWaveSumError
import HilbertEvaluationError
import HilbertOscillatoryPairing
import HilbertCriticalSpectralInput
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertCriticalHalfEval
open HilbertCriticalHalfWave HilbertCriticalLocalHalf HilbertTailFinal HilbertLogCellPartition HilbertActualTailOperator HilbertActualQuadrature HilbertOperatorRow HilbertScalarCubeBound HilbertSpectralInput HilbertEvaluationError HilbertOscillatoryPairing HilbertCriticalSpectralInput LogEmbeddingHilbert HilbertReciprocalCoercivity
set_option maxHeartbeats 1500000
theorem eval_half_weighted  :
    ∃ C>0,∀ᶠ n:ℕ in atTop,1≤anchor (1/2) n →
      ∃ v:Seq,(∀ j,v j=DualHahnCore.q (1/2) 0 (n+j)/(1+t (anchor (1/2) n) j)) ∧ ‖v‖≤C := by
  obtain ⟨A,hA,HA⟩:=local_half_bound 1 (by norm_num)
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨A*Real.sqrt (10*Real.pi),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn hN
  let N:=anchor (1/2) n
  let X0:=HilbertActualWaveError.X (1/2) n
  have hN':1≤N:=hN
  have hp:0<N:=by linarith
  have hX:1≤X0:=by dsimp [N,anchor] at hN';dsimp [X0];linarith
  let f:=fun j:ℕ=>DualHahnCore.q (1/2) 0 (n+j)/(1+t N j)
  let g:=HilbertLogRowSum.term X0 (Real.log N) 2
  have HG:=HilbertLogRowSum.row_sum X0 hX (Real.log N) 2 (by norm_num)
  have HC (j:ℕ):f j^2≤A^2*g j:=by
    have ht:=node_nonneg N hp j
    have htp:0<1+t N j:=by linarith
    have H:=H0 (n+j) (by omega) 0 (by norm_num : (0:ℝ)∈Icc 0 1)
    have EX:HilbertWaveLemma.X (1/2) (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    rw [EX] at H
    simp only [zero_pow (by norm_num:2≠0)] at H
    have Hsq:=pow_le_pow_left₀ (abs_nonneg _) H 2
    rw [sq_abs,mul_pow,Real.sq_sqrt (by unfold X;positivity)] at Hsq
    have Ht := sample_t (1/2) n j hN
    change t N j=HilbertLogRowSum.left X0 j-Real.log N at Ht
    unfold f g HilbertLogRowSum.term
    rw [div_pow,abs_of_nonneg (by rw [← Ht];exact ht),← Ht,← anchor_X]
    exact (div_le_div_of_nonneg_right Hsq (sq_nonneg _)).trans_eq (by ring)
  have HS:Summable (fun j:ℕ=>f j^2):=Summable.of_nonneg_of_le (fun _=>sq_nonneg _) HC (HG.1.mul_left _)
  let v:Seq:=⟨f,HilbertBoundedDiagonal.mem_square HS⟩
  have Hnorm:‖v‖^2=∑' j:ℕ,f j^2:=by
    have HH:=lp.hasSum_norm (by norm_num:0<(2:ℝ≥0∞).toReal) v
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using HH.tsum_eq.symm
  have HB:‖v‖^2≤A^2*(10*Real.pi):=by
    rw [Hnorm]
    exact (HS.tsum_le_tsum HC (HG.1.mul_left _)).trans (by rw [tsum_mul_left];gcongr;exact HG.2)
  refine ⟨v,fun j=>rfl,?_⟩
  apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact HB

theorem wave_half_error (D:ℝ) (hD:0≤D) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ hN:1≤anchor (1/2) n,∀ q:ℝ→ℝ,
    (∀ t≥0,|q t|≤D) →
    let N:=anchor (1/2) n
    let e:=fun j:ℕ=>DualHahnCore.q (1/2) 0 (n+j)*sample N q j-
        (1/Real.sqrt Real.pi)*q (HilbertLogCellPartition.t N j)/HilbertLogCellPartition.X N j
    Summable e ∧ |∑' j:ℕ,e j|≤C/N^2 := by
  obtain ⟨A,hA,HA⟩:=half_wave_zero
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨1+4*A*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn hN q Hq
  dsimp only
  let N:=anchor (1/2) n
  let e:=fun j:ℕ=>DualHahnCore.q (1/2) 0 (n+j)*sample N q j-
    (1/Real.sqrt Real.pi)*q (HilbertLogCellPartition.t N j)/HilbertLogCellPartition.X N j
  have hp:0<N:=by dsimp [N];linarith
  have Hpoint (j:ℕ):|e j|≤A*D/(HilbertLogCellPartition.X N j)^3 := by
    let y:=HilbertLogCellPartition.X N j
    let t:=HilbertLogCellPartition.t N j
    have hy:0<y:=by unfold y HilbertLogCellPartition.X;positivity
    have ht:0≤t:=HilbertLogCellPartition.node_nonneg N hp j
    have HX:HilbertWaveLemma.X (1/2) (n+j)=y:=by rw [show y=HilbertLogCellPartition.X N j from rfl,anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    have H:= H0 (n+j) (by omega)
    rw [HX] at H
    have E : e j=(Real.sqrt y*DualHahnCore.q (1/2) 0 (n+j)-(1/Real.sqrt Real.pi))*q t/y := by
      unfold e sample
      change DualHahnCore.q (1/2) 0 (n+j)*(Real.sqrt (1/y)*q t)-(1/Real.sqrt Real.pi)*q t/y = _
      rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
      have Hs:Real.sqrt y^2=y:=Real.sq_sqrt hy.le
      have Hsp:0<Real.sqrt y:=Real.sqrt_pos.mpr hy
      field_simp [hy.ne',Hsp.ne']
      linear_combination (-q t*DualHahnCore.q (1/2) 0 (n+j)*Real.sqrt Real.pi)*Hs
    rw [E,abs_div,abs_mul,abs_of_pos hy]
    calc
      _ ≤ (A/y^2*D)/y:=div_le_div_of_nonneg_right (mul_le_mul H (Hq t ht) (abs_nonneg _) (by positivity)) hy.le
      _ = _:=by dsimp [y];ring
  have HS:=inv_cube_sum_bound (N+1/2) (by linarith [hN])
  have HS' : Summable (fun j:ℕ=>A*D/(HilbertLogCellPartition.X N j)^3) := by
    simpa [HilbertLogCellPartition.X,div_eq_mul_inv] using HS.1.mul_left (A*D)
  have HE:Summable e:=Summable.of_norm_bounded HS' (fun j=>by simpa only [Real.norm_eq_abs] using Hpoint j)
  refine ⟨HE,?_⟩
  change |∑' j:ℕ,e j|≤_
  calc
    _ ≤ ∑' j:ℕ,|e j| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm HE.norm
    _ ≤ ∑' j:ℕ,A*D/(HilbertLogCellPartition.X N j)^3 := HE.abs.tsum_le_tsum Hpoint HS'
    _ = A*D*(∑' j:ℕ,1/(N+1/2+j)^3):=by simp [HilbertLogCellPartition.X,div_eq_mul_inv,tsum_mul_left]
    _ ≤ A*D*(4/(N+1/2)^2):=mul_le_mul_of_nonneg_left HS.2 (by positivity)
    _ ≤ A*D*(4/N^2):=by gcongr;linarith
    _ = (4*A*D)/N^2:=by ring
    _ ≤ _:=by change 4*A*D/N^2≤(1+4*A*D)/N^2;gcongr;linarith


#print axioms eval_half_weighted
#print axioms wave_half_error
end HilbertCriticalHalfEval
