import Hilbert18ThinRoots
open Filter Set
namespace Hilbert18PhaseLabels
open Hilbert18ThinRoots
set_option maxHeartbeats 1500000

noncomputable def label (t:ℝ):ℤ:=⌊t/Real.pi⌋
noncomputable def center (j:ℤ):ℝ:=((j:ℝ)+1/2)*Real.pi

theorem center_cos_zero (j:ℤ):Real.cos (center j)=0 := by
  unfold center
  rw [show ((j:ℝ)+1/2)*Real.pi=Real.pi/2+(j:ℝ)*Real.pi by ring,Real.cos_add_int_mul_pi,Real.cos_pi_div_two,mul_zero]

theorem center_distance (t:ℝ):|t-center (label t)|≤Real.pi/2 := by
  unfold center label
  have H1:=Int.floor_le (t/Real.pi)
  have H2:=Int.lt_floor_add_one (t/Real.pi)
  have H1':(⌊t/Real.pi⌋:ℤ) * Real.pi≤t:=(le_div_iff₀ Real.pi_pos).mp H1
  have H2':t<((⌊t/Real.pi⌋:ℤ)+1)*Real.pi:=(div_lt_iff₀ Real.pi_pos).mp H2
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem near_label (t δ:ℝ) (h:|Real.cos t|≤δ):|t-center (label t)|≤Real.pi/2*δ := by
  have H:2/Real.pi*|t-center (label t)|≤δ:=(local_cos_bound t _ (center_cos_zero _) (center_distance t)).trans h
  have H' := (div_le_iff₀ Real.pi_pos).mp (show 2*|t-center (label t)|/Real.pi≤δ by simpa [div_mul_eq_mul_div] using H)
  nlinarith

theorem label_lower (t:ℝ) (h:-(Real.pi/2)≤t):(-1:ℤ)≤label t := by
  unfold label
  apply Int.le_floor.mpr
  apply (le_div_iff₀ Real.pi_pos).mpr
  push_cast
  linarith [Real.pi_pos]

theorem label_nonneg (t:ℝ) (h:0≤t):0≤label t := by unfold label;exact Int.le_floor.mpr (by simpa using div_nonneg h Real.pi_pos.le)

theorem label_upper (t:ℝ) (m:ℕ) (h:t≤(m:ℝ)*Real.pi) (hc:|Real.cos t|<1):label t<(m:ℤ) := by
  have ht:t<(m:ℝ)*Real.pi:=by
    apply lt_of_le_of_ne h
    intro e
    rw [e] at hc
    have H:=Real.abs_cos_int_mul_pi (m:ℤ)
    push_cast at H
    linarith
  unfold label
  apply Int.floor_lt.mpr
  exact (div_lt_iff₀ Real.pi_pos).mpr (by exact_mod_cast ht)

#print axioms center_cos_zero
#print axioms center_distance
#print axioms near_label
#print axioms label_lower
#print axioms label_nonneg
#print axioms label_upper
end Hilbert18PhaseLabels
