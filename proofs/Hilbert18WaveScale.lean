import Hilbert18UniformWave
open Set
namespace Hilbert18WaveScale
open Hilbert18UniformWave

theorem waveScale_ge_one (α a L:ℝ) (ha:0≤a) (hL:0≤L) : 1≤waveScale α a L := by
  unfold waveScale
  split
  · rfl
  · split
    · linarith
    · linarith [le_min hL (div_nonneg zero_le_one ha)]

theorem waveScale_add (α a L t:ℝ) (ha:0≤a) (hL:0≤L) (ht:0≤t) :
    waveScale α a (L+t)≤waveScale α a L+t := by
  unfold waveScale
  split
  · linarith
  · split
    · linarith
    · by_cases h:L≤1/a
      · rw [min_eq_left h];linarith [min_le_left (L+t) (1/a)]
      · rw [min_eq_right (le_of_not_ge h)];linarith [min_le_right (L+t) (1/a)]

theorem waveScale_product (α a L t:ℝ) (ha:0≤a) (hL:0≤L) (ht:0≤t) :
    waveScale α a (L+t)≤waveScale α a L*(1+t) := by
  have H:=waveScale_add α a L t ha hL ht
  have J:=waveScale_ge_one α a L ha hL
  exact H.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr J) ht])

#print axioms waveScale_ge_one
#print axioms waveScale_add
#print axioms waveScale_product
end Hilbert18WaveScale
