import SignedAbelTests
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.Interval.Finset.Nat

open Filter Set
open scoped Topology
namespace SignedAbelCutoff
open SignedAbelWeights SignedAbelTests
set_option maxHeartbeats 1000000

noncomputable def clip (l h z : ℝ) : ℝ := max 0 (min 1 ((z-l)/(h-l)))
noncomputable def test (l h z : ℝ) : ℝ :=
  clip l h z / max l z - (1-clip l h z) / max (1-h) (1-z)

theorem clip_mem (l h z : ℝ) : clip l h z∈Icc (0:ℝ) 1 := by
  unfold clip
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

theorem clip_zero (l h z : ℝ) (hlh : l<h) (hz : z≤l) : clip l h z=0 := by
  unfold clip
  have H : (z-l)/(h-l)≤0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr hlh.le)
  exact max_eq_left ((min_le_right _ _).trans H)

theorem clip_one (l h z : ℝ) (hlh : l<h) (hz : h≤z) : clip l h z=1 := by
  unfold clip
  rw [min_eq_left (by rw [le_div_iff₀ (sub_pos.mpr hlh)]; linarith),max_eq_right (by norm_num)]

theorem test_continuous (l h : ℝ) (hl : 0<l) (hh : h<1) : Continuous (test l h) := by
  have H1 : Continuous (clip l h) := by unfold clip; fun_prop
  unfold test
  refine (H1.div (by fun_prop) (fun z => ne_of_gt (hl.trans_le (le_max_left _ _)))).sub ?_
  exact (continuous_const.sub H1).div (by fun_prop) (fun z => ne_of_gt ((sub_pos.mpr hh).trans_le (le_max_left _ _)))

theorem test_identity (l h z : ℝ) (hl : 0<l) (hlh : l<h) (hh : h<1) (hz : z∈Icc (0:ℝ) 1) :
    z*(1-z)*test l h z=clip l h z-z := by
  by_cases hz1 : z≤l
  · rw [test,clip_zero l h z hlh hz1,max_eq_left hz1,max_eq_right (by linarith : 1-h≤1-z)]
    field_simp [hl.ne',show 1-z≠0 by linarith]
    <;> ring
  · by_cases hz2 : h≤z
    · rw [test,clip_one l h z hlh hz2,max_eq_right (by linarith : l≤z),max_eq_left (by linarith : 1-z≤1-h)]
      field_simp [show z≠0 by linarith,show 1-h≠0 by linarith]
      <;> ring
    · rw [test,max_eq_right (le_of_not_ge hz1),max_eq_right (by linarith : 1-h≤1-z)]
      field_simp [show z≠0 by linarith,show 1-z≠0 by linarith]
      <;> ring

noncomputable def near (η : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.Icc ⌊(1-η)*((N:ℝ)+1)⌋₊ ⌈(1+η)*((N:ℝ)+1)⌉₊)

-- Shift the integer bands by one, since x N n uses n+1.
noncomputable def band (η : ℝ) (N : ℕ) : Finset ℕ :=
  (Finset.range (⌈(1+η)*((N:ℝ)+1)⌉₊+1)).filter
    (fun n => (1-η)*((N:ℝ)+1) < (n:ℝ)+1)

theorem band_mem (η : ℝ) (hη : 0<η) (N n : ℕ)
    (hlo : (1-η)*((N:ℝ)+1)<(n:ℝ)+1)
    (hhi : (n:ℝ)+1<(1+η)*((N:ℝ)+1)) : n∈band η N := by
  unfold band
  rw [Finset.mem_filter,Finset.mem_range]
  refine ⟨?_,hlo⟩
  have H := Nat.le_ceil ((1+η)*((N:ℝ)+1))
  have HH : (n:ℝ)<(⌈(1+η)*((N:ℝ)+1)⌉₊:ℝ)+1 := by linarith
  exact_mod_cast HH

theorem band_card (η : ℝ) (hη : 0<η) (hη1 : η<1/2) (N : ℕ) :
    ((band η N).card:ℝ)≤2*η*((N:ℝ)+1)+3 := by
  let lo := (1-η)*((N:ℝ)+1)
  let hi := (1+η)*((N:ℝ)+1)
  have hlo : 0≤lo := by unfold lo; exact mul_nonneg (by linarith) (by positivity)
  have hhi : 0≤hi := by unfold hi; positivity
  have HS : band η N ⊆ Finset.Icc ⌊lo⌋₊ ⌈hi⌉₊ := by
    intro n hn
    unfold band at hn
    rw [Finset.mem_filter,Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    refine ⟨?_,?_⟩
    swap
    · change n≤⌈(1+η)*((N:ℝ)+1)⌉₊; omega
    have HH := Nat.floor_le hlo
    have HH2 : (⌊lo⌋₊:ℝ)<(n:ℝ)+1 := HH.trans_lt hn.2
    have HH3 : ⌊lo⌋₊<n+1 := by exact_mod_cast HH2
    omega
  have HC := Finset.card_le_card HS
  rw [Nat.card_Icc] at HC
  have Hfloor := Nat.lt_floor_add_one lo
  have Hceil := Nat.ceil_lt_add_one hhi
  have Hle : ⌊lo⌋₊≤⌈hi⌉₊+1 := by
    have HH := (Nat.floor_le hlo).trans ((show lo≤hi by unfold lo hi; nlinarith).trans (Nat.le_ceil hi))
    exact Nat.le_trans (by exact_mod_cast HH) (Nat.le_succ _)
  have HC' : ((band η N).card:ℝ)≤(⌈hi⌉₊:ℝ)+1-(⌊lo⌋₊:ℝ) := by
    have H : ((band η N).card:ℝ)≤((⌈hi⌉₊+1-⌊lo⌋₊:ℕ):ℝ) := by exact_mod_cast HC
    simpa [Nat.cast_sub Hle] using H
  unfold lo hi at *
  linarith

#print axioms test_continuous
#print axioms test_identity
#print axioms band_card
end SignedAbelCutoff
