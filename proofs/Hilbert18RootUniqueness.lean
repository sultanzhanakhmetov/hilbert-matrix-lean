import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! The product-ratio mechanism in Lemma 5.1. Each factor is
log-concave on the zero-free interval, contributing a ratio ≥ 1.
Two selected zeros (with multiplicity) would each contribute ≥ 13/10.
Since (13/10)^2 > 8/5, an overall ratio ≤ 8/5 precludes two zeros.
These rational margins are strictly between the article's 4/3, 3/2
and 16/9 limits. -/
namespace Hilbert18RootUniqueness
open Finset

theorem product_ge_two {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → ℝ) (i j : ι) (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j)
    (h : ∀ k ∈ s, 1 ≤ r k) :
    r i * r j ≤ ∏ k ∈ s, r k := by
  have hj' : j ∈ s.erase i := mem_erase.mpr ⟨Ne.symm hij,hj⟩
  have hrest : 1 ≤ ∏ k ∈ (s.erase i).erase j, r k := by
    have H := Finset.prod_le_prod (s := (s.erase i).erase j) (f := fun _ => (1:ℝ)) (g := r)
      (by intro k hk; norm_num) (fun k hk => h k (mem_of_mem_erase (mem_of_mem_erase hk)))
    simpa using H
  have H1 := Finset.prod_erase_mul (s:=s) (f:=r) hi
  have H2 := Finset.prod_erase_mul (s:=s.erase i) (f:=r) hj'
  have hi0 : 0 ≤ r i := le_trans zero_le_one (h i hi)
  have hj0 : 0 ≤ r j := le_trans zero_le_one (h j hj)
  calc
    r i * r j ≤ (∏ k ∈ (s.erase i).erase j, r k) * (r i*r j) := by
      simpa using mul_le_mul_of_nonneg_right hrest (mul_nonneg hi0 hj0)
    _ = ∏ k ∈ s, r k := by
      rw [← H1, ← H2]
      ring

theorem at_most_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (r : ι → ℝ)
    (h : ∀ k ∈ s, 1 ≤ r k) (hprod : (∏ k ∈ s, r k) ≤ 8/5) :
    (s.filter fun k => 13/10 ≤ r k).card ≤ 1 := by
  classical
  by_contra hn
  have htwo : 1 < (s.filter fun k => 13/10 ≤ r k).card := by omega
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp htwo
  have hi' := mem_filter.mp hi
  have hj' := mem_filter.mp hj
  have hp := product_ge_two s r i j hi'.1 hj'.1 hij h
  have hm : (13/10 : ℝ)*(13/10) ≤ r i*r j :=
    mul_le_mul hi'.2 hj'.2 (by norm_num) (by linarith [hi'.2])
  linarith

#print axioms product_ge_two
#print axioms at_most_one
end Hilbert18RootUniqueness
