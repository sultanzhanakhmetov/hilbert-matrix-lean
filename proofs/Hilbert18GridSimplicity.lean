import Hilbert18GridIndex
open Set Filter
open scoped Topology
namespace Hilbert18GridSimplicity
open Hilbert18GridIndex Hilbert18GridCount Hilbert18RootCountProduct Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18Statement HilbertTailFinal
theorem simple_frequency_eventual (α A:ℝ) (ha:1/2≤α) (hA:0<A):
    ∀ᶠ n:ℕ in atTop,∀ i:Fin (Fintype.card (Fin n)),i.val<mCount α A n →
      ∀ j:Fin (Fintype.card (Fin n)),freqAt α n j=freqAt α n i→j=i := by
  filter_upwards [grid_index α A ha hA] with n H i hi j hj
  obtain ⟨Hiff,Hcard,Hlabel⟩:=H
  have HP:freqAt α n i∈Icc 0 (Real.pi*A+2) ∧ phaseL α (Real.log (anchor α n)) (freqAt α n i)≤(mCount α A n:ℝ)*Real.pi:=(Hiff i).mpr hi
  have hjm:j.val<mCount α A n:=(Hiff j).mp (by simpa only [hj] using HP)
  have Hi:=Hlabel i hi
  have Hj:=Hlabel j hjm
  rw [hj,Hi] at Hj
  exact Fin.ext (by exact_mod_cast Hj.symm)
theorem simple_eigenvalue_eventual (α A:ℝ) (ha:1/2≤α) (hA:0<A):
    ∀ᶠ n:ℕ in atTop,∀ i:Fin (Fintype.card (Fin n)),i.val<mCount α A n →
      ∀ j:Fin (Fintype.card (Fin n)),lambda n α j=lambda n α i→j=i := by
  filter_upwards [simple_frequency_eventual α A ha hA] with n H i hi j hj
  exact H i hi j (by unfold freqAt;rw [hj])
#print axioms simple_frequency_eventual
#print axioms simple_eigenvalue_eventual
end Hilbert18GridSimplicity
