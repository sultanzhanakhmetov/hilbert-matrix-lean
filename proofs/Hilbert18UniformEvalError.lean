import Hilbert18UniformWaveAll
import Hilbert18WaveScale
import HilbertCriticalGeneralWave
import HilbertCriticalGeneralEvalNorm
import HilbertScalarCubeBound
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace Hilbert18UniformEvalError
open HilbertCriticalGeneralWave HilbertCriticalRegularAmplitude HilbertCriticalGeneralEvalNorm HilbertActualQuadrature HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertScalarCubeBound HilbertActualTailOperator
set_option maxHeartbeats 1500000

open Hilbert18UniformWave Hilbert18UniformWaveAll Hilbert18WaveScale
theorem wave_sample_error_uniform (α Pmax D:ℝ) (hα:1/2≤α) (hmax:0<Pmax) (hD:0≤D) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax,∀ hN:1≤anchor α n,∀ q:ℝ→ℝ,
    (∀ t≥0,|q t|≤D) →
    let N:=anchor α n
    let e:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*sample N q j-
          mainWave α a (Real.log (X N j))*q (t N j)/X N j
    Summable e ∧ |∑' j:ℕ,e j|≤C*waveScale α a (Real.log N)/N^2 := by
  obtain ⟨A,hA,HA⟩:=wave_error_uniform α Pmax hα hmax
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HA
  refine ⟨1+6*A*D,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0] with n hn a ha hN q Hq
  dsimp only
  let N:=anchor α n
  let e:=fun j:ℕ=>DualHahnCore.q α (a^2) (n+j)*sample N q j-mainWave α a (Real.log (X N j))*q (t N j)/X N j
  have hp:0<N:=by linarith
  have hlog:=Real.log_nonneg hN
  let S:=waveScale α a (Real.log N)
  have hS:1≤S:=waveScale_ge_one α a _ ha.1 hlog
  let b:=fun j:ℕ=>A*D*S/(X N j)^3 + A*D/N/(X N j)^2
  have Hpoint (j:ℕ):|e j|≤b j:=by
    let y:=X N j
    let s:=t N j
    have hy:0<y:=by unfold y X;positivity
    have ht:0≤s:=node_nonneg N hp j
    have HX:HilbertWaveLemma.X α (n+j)=y:=by rw [show y=X N j from rfl,anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
    have H:=H0 (n+j) (by omega) a ha
    rw [HX] at H
    have E:e j=(Real.sqrt y*DualHahnCore.q α (a^2) (n+j)-mainWave α a (Real.log y))*q s/y:=by
      unfold e sample
      change DualHahnCore.q α (a^2) (n+j)*(Real.sqrt (1/y)*q s)-mainWave α a (Real.log y)*q s/y=_
      rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
      have Hs:Real.sqrt y^2=y:=Real.sq_sqrt hy.le
      have Hsp:0<Real.sqrt y:=Real.sqrt_pos.mpr hy
      field_simp [hy.ne',Hsp.ne']
      linear_combination (-q s*DualHahnCore.q α (a^2) (n+j))*Hs
    have Et:s=Real.log y-Real.log N:=by unfold s y t HilbertMidpointGeometry.node;rw [Real.log_div hy.ne' hp.ne']
    have Hscale:waveScale α a (Real.log y)≤S+s:=by rw [show Real.log y=Real.log N+s by linarith];exact waveScale_add α a _ _ ha.1 hlog ht
    have Hs:s≤y/N:=by
      have H:=Real.log_le_sub_one_of_pos (div_pos hy hp)
      rw [Real.log_div hy.ne' hp.ne',← Et] at H
      linarith
    rw [E,abs_div,abs_mul,abs_of_pos hy]
    calc
      _ ≤ (A*waveScale α a (Real.log y)/y^2*D)/y:=div_le_div_of_nonneg_right (mul_le_mul H (Hq s ht) (abs_nonneg _) (div_nonneg (mul_nonneg hA.le ((by norm_num : (0:ℝ)≤1).trans (waveScale_ge_one α a _ ha.1 (Real.log_nonneg (show 1≤y by dsimp [y,X];linarith))))) (sq_nonneg y))) hy.le
      _ ≤ (A*(S+s)/y^2*D)/y:=by gcongr
      _ = A*D*S/y^3 + A*D*s/y^3:=by ring
      _ ≤ b j:=by
        dsimp [b,y] at *
        apply add_le_add_left
        refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hs (by positivity)) (by positivity)).trans_eq ?_
        field_simp [hp.ne',show X N j≠0 by positivity]
        <;> ring
  have HS3:=inv_cube_sum_bound (N+1/2) (by linarith)
  have HS2:=CenteredGreenWeighted.inv_square_sum_bound (N+1/2) (by linarith)
  have HT3 : Summable (fun j:ℕ=>A*D*S/(X N j)^3):=by
    simpa [X,div_eq_mul_inv] using HS3.1.mul_left (A*D*S)
  have HT2 : Summable (fun j:ℕ=>A*D/N/(X N j)^2):=by
    simpa [X,div_eq_mul_inv] using HS2.1.mul_left (A*D/N)
  have HB:Summable b:=HT3.add HT2
  have HE:Summable e:=Summable.of_norm_bounded HB (fun j=>by simpa only [Real.norm_eq_abs] using Hpoint j)
  refine ⟨HE,?_⟩
  change |∑' j:ℕ,e j|≤(1+6*A*D)*S/N^2
  calc
    _ ≤ ∑' j:ℕ,|e j|:=by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm HE.norm
    _ ≤ ∑' j:ℕ,b j:=HE.abs.tsum_le_tsum Hpoint HB
    _ = A*D*S*(∑' j:ℕ,1/(N+1/2+j)^3)+A*D/N*(∑' j:ℕ,1/(N+1/2+j)^2):=by
      unfold b
      rw [Summable.tsum_add HT3 HT2]
      simp [X,div_eq_mul_inv,tsum_mul_left]
    _ ≤ A*D*S*(4/(N+1/2)^2)+A*D/N*(2/(N+1/2)):=by gcongr <;> [exact HS3.2;exact HS2.2]
    _ ≤ A*D*S*(4/N^2)+A*D/N*(2/N):=by gcongr <;> linarith
    _ ≤ _ := by
      apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
      field_simp [hp.ne']
      nlinarith [mul_nonneg (show 0≤A*D by positivity) (sub_nonneg.mpr hS)]


#print axioms wave_sample_error_uniform
end Hilbert18UniformEvalError
