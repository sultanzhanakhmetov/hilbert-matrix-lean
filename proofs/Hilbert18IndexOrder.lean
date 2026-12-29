import Mathlib.Data.Fin.Basic
import Mathlib.Tactic
namespace Hilbert18IndexOrder

/-- A strictly ordered initial segment of the spectrum has precisely
the same indices as its labels. -/
theorem initial_order {m N:ℕ} (f:Fin m→Fin N) (hf:StrictMono f)
    (hinit:∀ j:Fin m,∀ i:Fin N,i<f j→∃ k:Fin m,f k=i) :
    ∀ j:Fin m,(f j).val=j.val := by
  have H : ∀ k:ℕ, ∀ hk:k<m, (f ⟨k,hk⟩).val=k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      let j:Fin m:=⟨k,hk⟩
      by_cases hk0:k=0
      · subst k
        by_contra Hne
        have hpos:0<(f j).val:=Nat.pos_of_ne_zero Hne
        let i:Fin N:=⟨0,lt_trans hpos (f j).isLt⟩
        obtain ⟨q,hq⟩:=hinit j i hpos
        have Hle:f j≤f q:=hf.monotone (by change 0≤q.val;omega)
        rw [hq] at Hle
        exact (not_le_of_gt hpos) Hle
      · let j0:Fin m:=⟨k-1,by omega⟩
        have H0:(f j0).val=k-1:=ih (k-1) (by omega) j0.isLt
        have Hj:j0<j:=by change k-1<k;omega
        have Hlt:(f j0).val<(f j).val:=hf Hj
        have Hle:k≤(f j).val:=by omega
        change (f j).val=k
        apply le_antisymm _ Hle
        by_contra! h
        let i:Fin N:=⟨k,lt_trans h (f j).isLt⟩
        obtain ⟨q,hq⟩:=hinit j i h
        have Hq:q<j:=by apply hf.lt_iff_lt.mp;rw [hq];exact h
        have Hq0:q≤j0:=by change q.val≤k-1;change q.val<k at Hq;omega
        have Hfq:f q≤f j0:=hf.monotone Hq0
        rw [hq] at Hfq
        change k≤(f j0).val at Hfq
        omega
  intro j
  exact H j.val j.isLt

#print axioms initial_order
end Hilbert18IndexOrder
