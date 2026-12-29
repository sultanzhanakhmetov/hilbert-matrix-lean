import HilbertFixedWave
import HilbertSpectralInput
import HilbertBoundedPairing
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertWaveSumError
open HilbertFixedWave HilbertWaveLemma HilbertWaveDensity HilbertWaveFrequency HilbertTailFinal
  HilbertActualTailOperator HilbertActualQuadrature HilbertScalarCubeBound
set_option maxHeartbeats 1500000

noncomputable def leadReal (α a:ℝ) (j:ℕ):ℝ := 2*(leading α a j).re

theorem wave_sample_error (a α D:ℝ) (ha:0<a) (hα:1/2≤α) (hD:0≤D) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ hN:1≤anchor α n,∀ q:ℝ→ℝ,
    (∀ t≥0,|q t|≤D) →
    let N:=anchor α n
    let e:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*sample N q j-
        leadReal α a (n+j)*q (HilbertLogCellPartition.t N j)/HilbertLogCellPartition.X N j
    Summable e ∧ |∑' j:ℕ,e j|≤C/N^2 := by
  obtain ⟨A,hA,HA⟩:=fixed_error a α ha hα
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨1+4*A*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn hN q Hq
  dsimp only
  let N:=anchor α n
  let e:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*sample N q j-
    leadReal α a (n+j)*q (HilbertLogCellPartition.t N j)/HilbertLogCellPartition.X N j
  have hp:0<N:=by dsimp [N];linarith
  have Hpoint (j:ℕ):|e j|≤A*D/(HilbertLogCellPartition.X N j)^3 := by
    let y:=HilbertLogCellPartition.X N j
    let t:=HilbertLogCellPartition.t N j
    have hy:0<y:=by unfold y HilbertLogCellPartition.X;positivity
    have ht:0≤t:=HilbertLogCellPartition.node_nonneg N hp j
    have HX:HilbertWaveLemma.X α (n+j)=y:=by rw [show y=HilbertLogCellPartition.X N j from rfl,anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    have H:= (H0 (n+j) (by omega)).2
    rw [HX] at H
    have HC : (leading α a (n+j)+conj (leading α a (n+j)))=(leadReal α a (n+j):ℂ) := by
      apply Complex.ext <;> simp [leadReal] <;> ring
    rw [HC,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at H
    have E : e j=(Real.sqrt y*DualHahnCore.q α (a^2) (n+j)-leadReal α a (n+j))*q t/y := by
      unfold e sample
      change DualHahnCore.q α (a^2) (n+j)*(Real.sqrt (1/y)*q t)-leadReal α a (n+j)*q t/y = _
      rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
      have Hs:Real.sqrt y^2=y:=Real.sq_sqrt hy.le
      have Hsp:0<Real.sqrt y:=Real.sqrt_pos.mpr hy
      field_simp [hy.ne',Hsp.ne']
      linear_combination (-DualHahnCore.q α (a^2) (n+j)*q t)*Hs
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

#print axioms wave_sample_error
end HilbertWaveSumError
