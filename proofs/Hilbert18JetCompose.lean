import Hilbert18JetAlgebra
open Set Finset
namespace Hilbert18JetCompose
open Hilbert18JetAlgebra

theorem UB_comp {P s t : Set ℝ} {F G : ℝ→ℝ→ℝ} (hs : UniqueDiffOn ℝ s)
    (ht : UniqueDiffOn ℝ t) (hF : UB P s F) (hG : UB P t G)
    (hmaps : ∀ a∈P, MapsTo (F a) s t) :
    UB P s (fun a x=>G a (F a x)) := by
  constructor
  · intro a ha x hx m
    exact (hG.1 a ha (F a x) (hmaps a ha hx) m).comp x (hF.1 a ha x hx m)
  · intro m
    choose CF hCF BF using hF.2
    choose CG hCG BG using hG.2
    let D := 1+∑ i∈range (m+1), CF i
    let C := 1+∑ i∈range (m+1), CG i
    have hD : 1≤D := by dsimp [D]; linarith [sum_nonneg (s:=range (m+1)) (fun i hi=>hCF i)]
    have hC : 0≤C := by dsimp [C]; linarith [sum_nonneg (s:=range (m+1)) (fun i hi=>hCG i)]
    refine ⟨(m.factorial:ℝ)*C*D^m,by positivity,?_⟩
    intro a ha x hx
    have hf : ContDiffOn ℝ m (F a) s := fun z hz=>(hF.1 a ha z hz m).contDiffWithinAt
    have hg : ContDiffOn ℝ m (G a) t := fun z hz=>(hG.1 a ha z hz m).contDiffWithinAt
    have H:=norm_iteratedFDerivWithin_comp_le hg hf (n:=m) (by simp) ht hs (hmaps a ha) hx
      (C:=C) (D:=D)
      (fun i hi=>by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv ht (hG.1 a ha _ (hmaps a ha hx) i) (hmaps a ha hx)]
        have h := single_le_sum (f:=CG) (fun j _=>hCG j) (mem_range.mpr (Nat.lt_succ_of_le hi))
        exact (BG i a ha _ (hmaps a ha hx)).trans (by dsimp [C];linarith))
      (fun i hi1 hi=>by
        rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hF.1 a ha x hx i) hx]
        have h := single_le_sum (f:=CF) (fun j _=>hCF j) (mem_range.mpr (Nat.lt_succ_of_le hi))
        exact (BF i a ha x hx).trans ((show CF i≤D from by dsimp [D];linarith).trans (le_self_pow₀ hD (by omega))))
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs
      ((hG.1 a ha _ (hmaps a ha hx) m).comp x (hF.1 a ha x hx m)) hx] at H
    exact H

#print axioms UB_comp
end Hilbert18JetCompose
