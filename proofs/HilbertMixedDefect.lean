import HilbertMixedResidual
import HilbertMixedEuler

open Filter Set
open scoped Topology
namespace HilbertMixedDefect
open HilbertWaveFrequency HilbertWaveMixed HilbertWaveSmooth HilbertMixedResidual HilbertMixedEuler
set_option maxHeartbeats 1000000

noncomputable def defect (b a σ X : ℝ) : ℂ :=
  let dp : ℝ := (X+1/2)^2-σ^2
  let dm : ℝ := (X-1/2)^2-σ^2
  (dp:ℂ)*(mixed b a 0 0 X-mixed b a 0 0 (X+1))+
  (dm:ℂ)*(mixed b a 0 0 X-mixed b a 0 0 (X-1))-
  ((a^2+1/4:ℝ):ℂ)*mixed b a 0 0 X

theorem defect_eq (b a σ X : ℝ) (hX : 0<X) :
    defect b a σ X=compareDefect b a σ X 0 := by
  unfold defect compareDefect
  dsimp
  have H := normalized_euler b a X hX
  push_cast at H ⊢
  linear_combination -H

theorem compareDefect_uniform (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X)
    (hσ : |σ|≤X-1) (l : ℕ) (hl : l≤6) :
    ‖compareDefect b a σ X l‖≤
      (1/4+σ^2+1/3+2^(9/2:ℝ))*M b a X*X^(-5/2:ℝ) := by
  have hp : 0<X := by linarith
  have hm : 0≤M b a X := by unfold M; positivity
  have hraw := compareDefect_bound_raw b a σ X hb hX hσ l hl
  have hmid : X*X^(-7/2:ℝ) = X^(-5/2:ℝ) := by
    calc
      _ = X^(1:ℝ)*X^(-7/2:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hp]; congr 1; norm_num
  have hh : (X-1)^(-9/2:ℝ) ≤ (X/2)^(-9/2:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hxpow : X^2*(X/2)^(-9/2:ℝ) = 2^(9/2:ℝ)*X^(-5/2:ℝ) := by
    rw [Real.div_rpow hp.le (by norm_num : (0:ℝ) ≤ 2)]
    have htwo : (2:ℝ)^(-9/2:ℝ) = ((2:ℝ)^(9/2:ℝ))⁻¹ := by
      rw [show (-9/2:ℝ) = -(9/2) by ring]
      exact Real.rpow_neg (by norm_num) _
    rw [htwo, div_inv_eq_mul]
    have hXp : X^2 = X^(2:ℝ) := (Real.rpow_two X).symm
    calc
      _ = (X^(2:ℝ)*X^(-9/2:ℝ))*2^(9/2:ℝ) := by rw [hXp]; ring
      _ = _ := by rw [← Real.rpow_add hp]; norm_num; ring
  calc
    _ ≤ (1/4+σ^2)*(M b a X*X^(-5/2:ℝ)) +
      (X/3)*(M b a X*X^(-7/2:ℝ)) + X^2*(M b a X*(X-1)^(-9/2:ℝ)) := hraw
    _ ≤ (1/4+σ^2)*(M b a X*X^(-5/2:ℝ)) +
      (X/3)*(M b a X*X^(-7/2:ℝ)) + X^2*(M b a X*(X/2)^(-9/2:ℝ)) := by gcongr
    _ = _ := by
      rw [show (X/3)*(M b a X*X^(-7/2:ℝ))=M b a X/3*(X*X^(-7/2:ℝ)) by ring,hmid,
          show X^2*(M b a X*(X/2)^(-9/2:ℝ))=M b a X*(X^2*(X/2)^(-9/2:ℝ)) by ring,hxpow]
      ring

theorem defect_frequency_uniform (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X)
    (hσ : |σ|≤X-1) (l : ℕ) (hl : l≤6) :
    ‖iteratedDeriv l (fun z => defect b z σ X) a‖≤
      (1/4+σ^2+1/3+2^(9/2:ℝ))*M b a X*X^(-5/2:ℝ) := by
  simp_rw [defect_eq b _ σ X (by linarith)]
  rw [compareDefect_iterated]
  exact compareDefect_uniform b a σ X hb hX hσ l hl

#print axioms defect_eq
#print axioms compareDefect_uniform
#print axioms defect_frequency_uniform
end HilbertMixedDefect
