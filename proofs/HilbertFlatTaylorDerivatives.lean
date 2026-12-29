import HilbertFlatTaylor
open Filter Set
open scoped Topology
namespace HilbertFlatTaylorDerivatives
open HilbertFlatTaylor
set_option maxHeartbeats 1000000

theorem derivative_flat (f : ℝ→ℝ) (r : ℝ) (hr : 0<r) (j p : ℕ)
    (hf : ContDiffOn ℝ (p+j:ℕ) f (Iio r)) (hz : ∀ x≤0,f x=0) :
    ContDiffOn ℝ p (iteratedDeriv j f) (Iio r) ∧ ∀ t≤0, iteratedDeriv j f t=0 := by
  induction j generalizing p with
  | zero => simp only [Nat.add_zero,iteratedDeriv_zero] at hf ⊢; exact ⟨hf,hz⟩
  | succ j ih =>
    have HH : ContDiffOn ℝ ((p+1:ℕ)+j) f (Iio r) := by
      rw [← Nat.cast_add,show p+1+j=p+(j+1) by omega]
      exact hf
    obtain ⟨Hs,Hz⟩ := ih (p+1) HH
    rw [iteratedDeriv_succ]
    have Hs' : ContDiffOn ℝ ((p:WithTop ℕ∞)+1) (iteratedDeriv j f) (Iio r) := by
      exact_mod_cast Hs
    have Hd := (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio).1 Hs'
    refine ⟨Hd.2.2,?_⟩
    intro t ht
    have Ht : t∈Iio r := ht.trans_lt hr
    have HC : ContDiffAt ℝ 1 (iteratedDeriv j f) t :=
      (Hs.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le p))).contDiffAt (Iio_mem_nhds Ht)
    have Hdiff := HC.differentiableAt (by norm_num)
    have Hwithin := Hdiff.hasDerivAt.hasDerivWithinAt (s:=Iic 0)
    have Hzero : HasDerivWithinAt (iteratedDeriv j f) 0 (Iic 0) t := by
      apply (hasDerivWithinAt_const t (Iic 0) (0:ℝ)).congr
      · exact fun y hy=>Hz y hy
      · exact Hz t ht
    have HU := uniqueDiffOn_Iic (0:ℝ) t ht
    rw [← Hwithin.derivWithin HU,Hzero.derivWithin HU]

theorem derivative_flat_uniform (f : ℝ→ℝ) (r : ℝ) (hr : 0<r) (j p : ℕ)
    (hf : ContDiffOn ℝ (p+j:ℕ) f (Iio r)) (hz : ∀ x≤0,f x=0) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ), ∀ u∈Icc (0:ℝ) ρ, |iteratedDeriv j f u|≤ρ^p := by
  obtain ⟨Hs,Hz⟩ := derivative_flat f r hr j p hf hz
  exact flat_small_uniform _ r hr p Hs Hz

#print axioms derivative_flat
#print axioms derivative_flat_uniform
end HilbertFlatTaylorDerivatives
