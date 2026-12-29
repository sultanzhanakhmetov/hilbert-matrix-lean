import HilbertMixedDefect
import DividedFrequencyJet

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval
namespace HilbertRealResidual
open HilbertWaveFrequency HilbertWaveMixed HilbertWaveSmooth HilbertMixedResidual HilbertMixedDefect DividedFrequencyJet
set_option maxHeartbeats 1000000

noncomputable def reJet (b σ X : ℝ) (l : ℕ) (a : ℝ) := (compareDefect b a σ X l).re
noncomputable def imJet (b σ X : ℝ) (l : ℕ) (a : ℝ) := (compareDefect b a σ X l).im

theorem reJet_hasDeriv (b σ X : ℝ) (l : ℕ) (a : ℝ) :
    HasDerivAt (reJet b σ X l) (reJet b σ X (l+1) a) a := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt a (compareDefect_hasDeriv b a σ X l)

theorem imJet_hasDeriv (b σ X : ℝ) (l : ℕ) (a : ℝ) :
    HasDerivAt (imJet b σ X l) (imJet b σ X (l+1) a) a := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt a (compareDefect_hasDeriv b a σ X l)

theorem reJet_iterated (b a σ X : ℝ) (l : ℕ) :
    iteratedDeriv l (reJet b σ X 0) a=reJet b σ X l a := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv l (reJet b σ X 0)=reJet b σ X l from funext ih]
    exact (reJet_hasDeriv b σ X l a).deriv

theorem zero_wave_eq_real (b x : ℝ) (hx : 0<x) :
    mixed b 0 0 0 x=((x^(-1/2:ℝ):ℝ):ℂ) := by
  simp only [mixed,expnt,Nat.cast_zero,sub_zero,jet,pow_zero,one_mul,phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),← Complex.ofReal_log hx.le,Real.rpow_def_of_pos hx,Complex.ofReal_exp]
  push_cast
  congr 1

theorem imJet_zero (b σ X : ℝ) (hX : 2≤X) : imJet b σ X 0 0=0 := by
  rw [imJet,← defect_eq b 0 σ X (by linarith)]
  unfold defect
  dsimp
  rw [zero_wave_eq_real b X (by linarith),zero_wave_eq_real b (X+1) (by linarith),zero_wave_eq_real b (X-1) (by linarith)]
  simp [Complex.mul_im,Complex.sub_im,Complex.add_im]

noncomputable def reResidual (b σ X : ℝ) (a : ℝ) := (defect b a σ X).re
noncomputable def divResidual (b σ X : ℝ) : ℝ→ℝ := divided (imJet b σ X) 0

theorem reResidual_bound (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X) (hσ : |σ|≤X-1)
    (l : ℕ) (hl : l≤5) :
    |iteratedDeriv l (reResidual b σ X) a|≤
      (1/4+σ^2+1/3+2^(9/2:ℝ))*M b a X*X^(-5/2:ℝ) := by
  have E : reResidual b σ X=reJet b σ X 0 := by
    funext z
    unfold reResidual reJet
    rw [defect_eq b z σ X (by linarith)]
  rw [E,reJet_iterated]
  exact (Complex.abs_re_le_norm _).trans (compareDefect_uniform b a σ X hb hX hσ l (by omega))

theorem divResidual_eq (b a σ X : ℝ) (hX : 2≤X) (ha : a≠0) :
    divResidual b σ X a=(defect b a σ X).im/a := by
  unfold divResidual
  rw [divided_eq (imJet b σ X) (imJet_hasDeriv b σ X) a ha (imJet_zero b σ X hX)]
  unfold imJet
  rw [← defect_eq b a σ X (by linarith)]

theorem M_le (b a z X : ℝ) (hz : |z|≤|a|) : M b z X≤M b a X := by
  unfold M
  gcongr

theorem divResidual_bound (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X) (hσ : |σ|≤X-1)
    (l : ℕ) (hl : l≤5) :
    |iteratedDeriv l (divResidual b σ X) a|≤
      (1/4+σ^2+1/3+2^(9/2:ℝ))*M b a X*X^(-5/2:ℝ) := by
  unfold divResidual
  rw [divided_iterated (imJet b σ X) (imJet_hasDeriv b σ X)]
  apply divided_bound (imJet b σ X) (imJet_hasDeriv b σ X)
  intro z hz
  calc
    _ ≤ ‖compareDefect b z σ X (l+1)‖ := Complex.abs_im_le_norm _
    _ ≤ (1/4+σ^2+1/3+2^(9/2:ℝ))*M b z X*X^(-5/2:ℝ) :=
      compareDefect_uniform b z σ X hb hX hσ _ (by omega)
    _ ≤ _ := by
      have H := M_le b a z X hz
      gcongr

#print axioms reResidual_bound
#print axioms divResidual_eq
#print axioms divResidual_bound
end HilbertRealResidual
