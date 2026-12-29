import ReferenceSymbolAnalytic
import Hilbert18JetCompose
import Hilbert18JetAdd
open Set
namespace Hilbert18JetTransfer
open Hilbert18JetAlgebra Hilbert18JetCompose Hilbert18JetAdd

theorem UB_congr {P s : Set ℝ} {F G : ℝ→ℝ→ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : UB P s F) (hG : ∀ a∈P, ∀ x∈s, ∀ m:ℕ, ContDiffAt ℝ m (G a) x)
    (he : ∀ a∈P, EqOn (G a) (F a) s) : UB P s G := by
  refine ⟨hG,?_⟩
  intro m
  obtain ⟨M,hM,HM⟩:=hF.2 m
  refine ⟨M,hM,?_⟩
  intro a ha x hx
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hG a ha x hx m) hx,
    iteratedFDerivWithin_congr (he a ha) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv hs (hF.1 a ha x hx m) hx]
  exact HM a ha x hx

theorem UB_union {P s t : Set ℝ} {F : ℝ→ℝ→ℝ}
    (hs : UB P s F) (ht : UB P t F) : UB P (s∪t) F := by
  refine ⟨?_,?_⟩
  · intro a ha x hx m
    exact hx.elim (fun h=>hs.1 a ha x h m) (fun h=>ht.1 a ha x h m)
  · intro m
    obtain ⟨M,hM,HM⟩:=hs.2 m
    obtain ⟨N,hN,HN⟩:=ht.2 m
    refine ⟨max M N,hM.trans (le_max_left _ _),?_⟩
    intro a ha x hx
    exact hx.elim (fun h=>(HM a ha x h).trans (le_max_left _ _))
      (fun h=>(HN a ha x h).trans (le_max_right _ _))

theorem UB_range {P s : Set ℝ} {F : ℝ→ℝ→ℝ} (hF : UB P s F) :
    ∃ M≥0, ∀ a∈P, ∀ x∈s, |F a x|≤M := by
  obtain ⟨M,hM,HM⟩:=hF.2 0
  refine ⟨M,hM,?_⟩
  intro a ha x hx
  simpa [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs] using HM a ha x hx

theorem UB_inv {P s : Set ℝ} {F : ℝ→ℝ→ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : UB P s F) {l : ℝ} (hl : 0<l) (h : ∀ a∈P, ∀ x∈s,l≤F a x) :
    UB P s (fun a x=>(F a x)⁻¹) := by
  obtain ⟨M,hM,HM⟩:=UB_range hF
  let t:=Icc (l/2) (max l M+1)
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_Icc (by linarith [le_max_left l M])
  have H : UB P t (fun _ x=>x⁻¹) := by
    apply UB.of_fixed ht isCompact_Icc
    intro x hx m
    exact (analyticAt_id.inv (show x≠0 from by have := hx.1; linarith)).contDiffAt
  apply UB_comp hs ht hF H
  intro a ha x hx
  exact ⟨by linarith [h a ha x hx],by linarith [(le_abs_self (F a x)).trans (HM a ha x hx),le_max_right l M]⟩

theorem UB_log {P s : Set ℝ} {F : ℝ→ℝ→ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : UB P s F) {l : ℝ} (hl : 0<l) (h : ∀ a∈P, ∀ x∈s,l≤F a x) :
    UB P s (fun a x=>Real.log (F a x)) := by
  obtain ⟨M,hM,HM⟩:=UB_range hF
  let t:=Icc (l/2) (max l M+1)
  have ht : UniqueDiffOn ℝ t := uniqueDiffOn_Icc (by linarith [le_max_left l M])
  have H : UB P t (fun _ x=>Real.log x) := by
    apply UB.of_fixed ht isCompact_Icc
    intro x hx m
    exact ((analyticAt_id : AnalyticAt ℝ (fun x:ℝ=>x) x).log (show 0<x from by have := hx.1; linarith)).contDiffAt
  apply UB_comp hs ht hF H
  intro a ha x hx
  exact ⟨by linarith [h a ha x hx],by linarith [(le_abs_self (F a x)).trans (HM a ha x hx),le_max_right l M]⟩

#print axioms UB_congr
#print axioms UB_union
#print axioms UB_range
#print axioms UB_inv
#print axioms UB_log
end Hilbert18JetTransfer
