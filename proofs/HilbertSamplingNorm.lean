import HilbertSamplingBound
import HilbertSchurMatrix
open Filter Set
open scoped Topology ENNReal
namespace HilbertSamplingNorm
open HilbertLogCellPartition HilbertMidpointGeometry HilbertSamplingBound
set_option maxHeartbeats 1000000

theorem sampling_norm (η : ℝ) (hη : 0<η) :
    ∃ C>0,∀ (N A : ℝ),1≤N → 0≤A → ∀ (f : ℕ→ℝ),
    (∀ j, |f j|≤A*Real.sqrt (1/(X N j))*(1+t N j)*Real.exp (-η*t N j)) →
    ∃ x : lp (fun _ : ℕ=>ℝ) 2, (∀ j,x j=f j) ∧ ‖x‖≤C*A := by
  obtain ⟨B,hB,HB⟩:=sampling_bound η hη
  refine ⟨Real.sqrt B,Real.sqrt_pos.mpr hB,?_⟩
  intro N A hN hA f Hf
  let g:=fun j:ℕ=>(1/(X N j))*(1+t N j)^2*Real.exp (-2*η*t N j)
  have Hg := HB N hN
  have Hpoint (j:ℕ) : (f j)^2≤A^2*g j := by
    have H := pow_le_pow_left₀ (abs_nonneg _) (Hf j) 2
    rw [sq_abs,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by unfold X;positivity),← Real.exp_nat_mul] at H
    dsimp [g]
    convert H using 1 <;> push_cast <;> ring_nf
  have HS : Summable (fun j:ℕ=>(f j)^2) := Summable.of_nonneg_of_le (fun _=>sq_nonneg _) Hpoint (Hg.1.mul_left _)
  have Hmem : Memℓp f 2 := by
    apply (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).2
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using HS
  let x : lp (fun _ : ℕ=>ℝ) 2 := ⟨f,Hmem⟩
  refine ⟨x,fun _=>rfl,?_⟩
  have Hx : HasSum (fun j:ℕ=>(x j)^2) (‖x‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
      lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x
  have HE : ‖x‖^2≤A^2*B := by
    rw [← Hx.tsum_eq]
    calc
      _ ≤ ∑' j,A^2*g j := Hx.summable.tsum_le_tsum Hpoint (Hg.1.mul_left _)
      _ = A^2*(∑' j,g j) := by rw [tsum_mul_left]
      _ ≤ _ := mul_le_mul_of_nonneg_left Hg.2 (sq_nonneg _)
  have HR : (Real.sqrt B*A)^2=A^2*B := by rw [mul_pow,Real.sq_sqrt hB.le,mul_comm]
  nlinarith [norm_nonneg x,Real.sqrt_nonneg B,mul_nonneg (Real.sqrt_nonneg B) hA]

#print axioms sampling_norm
end HilbertSamplingNorm
