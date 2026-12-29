import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

open Filter Set Finset
open scoped Topology
namespace HilbertLocalProduct
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

theorem local_mul_deriv (f g : ℝ→A) (x : ℝ) (m : ℕ) (hf : ContDiffAt ℝ m f x)
    (hg : ContDiffAt ℝ m g x) :
    ‖iteratedDeriv m (fun y => f y*g y) x‖≤
      ∑ i∈range (m+1),(m.choose i:ℝ)*‖iteratedDeriv i f x‖*‖iteratedDeriv (m-i) g x‖ := by
  rcases hf.contDiffOn' le_rfl (by simp) with ⟨u,hu,hxu,hfu⟩
  rcases hg.contDiffOn' le_rfl (by simp) with ⟨v,hv,hxv,hgv⟩
  have E : insert x (Set.univ : Set ℝ)=Set.univ := by ext y; simp
  rw [E,Set.univ_inter] at hfu hgv
  let s := u∩v
  have hs : IsOpen s := hu.inter hv
  have hxs : x∈s := ⟨hxu,hxv⟩
  have Hf : ContDiffOn ℝ m f s := hfu.mono inter_subset_left
  have Hg : ContDiffOn ℝ m g s := hgv.mono inter_subset_right
  have H := norm_iteratedFDerivWithin_mul_le Hf Hg hs.uniqueDiffOn hxs (le_refl (m:WithTop ℕ∞))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hf.mul hg) hxs] at H
  simp only [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at H
  apply H.trans_eq
  apply sum_congr rfl
  intro i hi
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hf.of_le (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi))) hxs,
      iteratedFDerivWithin_eq_iteratedFDeriv hs.uniqueDiffOn (hg.of_le (by exact_mod_cast Nat.sub_le m i)) hxs]
  simp [norm_iteratedFDeriv_eq_norm_iteratedDeriv]

theorem local_mul_deriv_bound (f g : ℝ→A) (x : ℝ) (m : ℕ) (hf : ContDiffAt ℝ m f x)
    (hg : ContDiffAt ℝ m g x) (F G : ℝ) (hF : 0≤F) (hG : 0≤G)
    (hfb : ∀ i≤m, ‖iteratedDeriv i f x‖≤F) (hgb : ∀ i≤m, ‖iteratedDeriv i g x‖≤G) :
    ‖iteratedDeriv m (fun y => f y*g y) x‖≤2^m*F*G := by
  calc
    _ ≤ ∑ i∈range (m+1),(m.choose i:ℝ)*‖iteratedDeriv i f x‖*‖iteratedDeriv (m-i) g x‖ := local_mul_deriv f g x m hf hg
    _ ≤ ∑ i∈range (m+1),(m.choose i:ℝ)*F*G := by
      apply sum_le_sum
      intro i hi
      gcongr
      · exact hfb i (Nat.le_of_lt_succ (mem_range.mp hi))
      · exact hgb _ (Nat.sub_le _ _)
    _ = _ := by
      rw [← sum_mul,← sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,Nat.cast_ofNat]

#print axioms local_mul_deriv
#print axioms local_mul_deriv_bound
end HilbertLocalProduct
