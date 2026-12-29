import Hilbert18GridCount
import Hilbert18IndexOrder
open Filter Set
open scoped Topology
namespace Hilbert18GridIndex
open Hilbert18GridCount Hilbert18IndexOrder Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18PhaseRoots HilbertTailFinal
set_option maxHeartbeats 1000000

theorem grid_index (α A:ℝ) (ha:1/2≤α) (hA:0<A):
    ∀ᶠ n:ℕ in atTop,
      let L:=Real.log (anchor α n)
      let B:=Real.pi*A+2
      let m:=mCount α A n
      let P:=fun i:Fin (Fintype.card (Fin n))=>freqAt α n i∈Icc 0 B ∧ phaseL α L (freqAt α n i)≤(m:ℝ)*Real.pi
      (∀ i:Fin (Fintype.card (Fin n)),P i ↔ i.val<m) ∧
      m≤Fintype.card (Fin n) ∧
      ∀ i:Fin (Fintype.card (Fin n)),i.val<m→label (phaseL α L (freqAt α n i))=(i.val:ℤ) := by
  classical
  filter_upwards [grid_count α A ha hA] with n H
  dsimp only at H ⊢
  let L:=Real.log (anchor α n)
  let B:=Real.pi*A+2
  let m:=mCount α A n
  let N:=Fintype.card (Fin n)
  let P:=fun i:Fin N=>freqAt α n i∈Icc 0 B ∧ phaseL α L (freqAt α n i)≤(m:ℝ)*Real.pi
  let ℓ:=fun i:Fin N=>label (phaseL α L (freqAt α n i))
  obtain ⟨Hcount,Hrange,Hmono,Hdown⟩:=H
  have HF:∀ j:Fin m, ∃! i:Fin N,P i ∧ ℓ i=(j.val:ℤ):=Hcount
  let f:Fin m→Fin N:=fun j=>Classical.choose (HF j).exists
  have Hf(j:Fin m):P (f j) ∧ ℓ (f j)=(j.val:ℤ):=Classical.choose_spec (HF j).exists
  have Huniq (j:Fin m) (i:Fin N)(hi:P i ∧ ℓ i=(j.val:ℤ)):i=f j:=(HF j).unique hi (Hf j)
  have Hstrict:StrictMono f:=by
    intro j k hjk
    by_contra! Hbad
    have Hm:=Hmono (Hf k).1 (Hf j).1 Hbad
    change ℓ (f k)≤ℓ (f j) at Hm
    rw [(Hf k).2,(Hf j).2] at Hm
    change j.val<k.val at hjk
    exact (not_le_of_gt hjk) (by exact_mod_cast Hm)
  have Hsurj(i:Fin N)(hi:P i):∃ j:Fin m,f j=i:=by
    have Hb:0≤ℓ i ∧ ℓ i<(m:ℤ):=Hrange i hi
    let j:Fin m:=⟨(ℓ i).toNat,by
      have H:ℓ i<(m:ℤ):=Hb.2
      omega⟩
    have He:ℓ i=(j.val:ℤ):=by dsimp [j];omega
    exact ⟨j,(Huniq j i ⟨hi,He⟩).symm⟩
  have Hinit(j:Fin m)(i:Fin N)(hi:i<f j):∃ k:Fin m,f k=i:=
    Hsurj i (Hdown i (f j) hi.le (Hf j).1)
  have Hindex:=initial_order f Hstrict Hinit
  have Hcard:m≤N:=by simpa using Fintype.card_le_of_injective f Hstrict.injective
  have Hiff(i:Fin N):P i↔i.val<m:=by
    constructor
    · intro hi
      obtain ⟨j,hj⟩:=Hsurj i hi
      rw [← hj,Hindex j];exact j.isLt
    · intro hi
      let j:Fin m:=⟨i.val,hi⟩
      have He:f j=i:=Fin.ext (Hindex j)
      exact He ▸ (Hf j).1
  refine ⟨Hiff,Hcard,?_⟩
  intro i hi
  let j:Fin m:=⟨i.val,hi⟩
  have He:f j=i:=Fin.ext (Hindex j)
  change ℓ i=(i.val:ℤ)
  rw [← He, Hindex j]
  exact (Hf j).2

#print axioms grid_index
end Hilbert18GridIndex
