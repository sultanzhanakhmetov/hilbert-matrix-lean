import Hilbert18PhaseRoots
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Set
namespace Hilbert18ThinRoots
open Hilbert18PhaseRoots

theorem local_cos_bound (t τ : ℝ) (hτ : Real.cos τ=0) (hnear : |t-τ|≤Real.pi/2) :
    2/Real.pi*|t-τ|≤|Real.cos t| := by
  have hsin : |Real.sin τ|=1 := by
    have h := Real.sin_sq_add_cos_sq τ
    rw [hτ] at h
    have he : |Real.sin τ|^2 = 1^2 := by rw [sq_abs]; nlinarith
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp he
  have H : |Real.cos t|=|Real.sin (t-τ)| := by
    conv_lhs => rw [show t=(t-τ)+τ by ring,Real.cos_add,hτ,mul_zero,zero_sub,abs_neg,abs_mul,hsin,mul_one]
  rw [H]
  exact Real.mul_abs_le_abs_sin hnear

theorem thin_root (α L B C r u δ : ℝ) (ha : 1/2≤α) (hL0 : 0<L)
    (hL : 2*C≤L) (hC : ∀ x ∈ Icc 0 B, |Hilbert18PhaseSlope.thetaSlope α x|≤C)
    (hr : r ∈ Icc 0 B) (hu : u ∈ Icc 0 B)
    (hphase : Real.cos (phaseL α L u)=0)
    (hnear : |phaseL α L r-phaseL α L u|≤Real.pi/2)
    (herr : |Real.cos (phaseL α L r)|≤δ) :
    |r-u|≤ Real.pi*δ/L := by
  have Habs : (L/2)*|r-u|≤|phaseL α L r-phaseL α L u| := by
    rcases le_total u r with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact (phase_lower_lipschitz α L B C ha hL hC u r hu hr h).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_sub_comm]
      have H := phase_lower_lipschitz α L B C ha hL hC r u hr hu h
      linarith [H,le_abs_self (phaseL α L u-phaseL α L r)]
  have H := (local_cos_bound (phaseL α L r) (phaseL α L u) hphase hnear).trans herr
  apply (le_div_iff₀ hL0).mpr
  -- direct clearing of positive π in the sine bound
  have H₂ := (div_le_iff₀ Real.pi_pos).mp (show 2*|phaseL α L r-phaseL α L u|/Real.pi≤δ by
    simpa [div_mul_eq_mul_div] using H)
  nlinarith only [Habs,H₂]

#print axioms local_cos_bound
#print axioms thin_root
end Hilbert18ThinRoots
