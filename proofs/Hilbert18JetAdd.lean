import Hilbert18JetAlgebra
open Set
namespace Hilbert18JetAdd
open Hilbert18JetAlgebra

theorem UB_add {P s : Set ℝ} {F G : ℝ→ℝ→ℝ} (hF : UB P s F) (hG : UB P s G) :
    UB P s (fun a x=>F a x+G a x) := by
  constructor
  · intro a ha x hx m; exact (hF.1 a ha x hx m).add (hG.1 a ha x hx m)
  · intro m
    obtain ⟨C,hC,HC⟩:=hF.2 m
    obtain ⟨D,hD,HD⟩:=hG.2 m
    refine ⟨C+D,add_nonneg hC hD,?_⟩
    intro a ha x hx
    rw [iteratedFDeriv_add_apply' (hF.1 a ha x hx m) (hG.1 a ha x hx m)]
    exact (norm_add_le _ _).trans (add_le_add (HC a ha x hx) (HD a ha x hx))

theorem UB_neg {P s : Set ℝ} {F : ℝ→ℝ→ℝ} (hF : UB P s F) :
    UB P s (fun a x=> -F a x) := by
  constructor
  · intro a ha x hx m; exact (hF.1 a ha x hx m).neg
  · intro m
    obtain ⟨C,hC,HC⟩:=hF.2 m
    refine ⟨C,hC,?_⟩
    intro a ha x hx
    change ‖iteratedFDeriv ℝ m (-F a) x‖≤C
    rw [iteratedFDeriv_neg_apply,norm_neg]
    exact HC a ha x hx

theorem UB_sub {P s : Set ℝ} {F G : ℝ→ℝ→ℝ} (hF : UB P s F) (hG : UB P s G) :
    UB P s (fun a x=>F a x-G a x) := by
  simpa only [sub_eq_add_neg] using UB_add hF (UB_neg hG)

theorem UB_const_parameter {P s : Set ℝ} {f : ℝ→ℝ} (M : ℝ) (hM : 0≤M)
    (h : ∀ a∈P, |f a|≤M) : UB P s (fun a _=>f a) := by
  refine ⟨fun a ha x hx m=>contDiffAt_const,?_⟩
  intro m
  refine ⟨M,hM,?_⟩
  intro a ha x hx
  by_cases hm : m=0
  · subst m
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_zero,Real.norm_eq_abs]
    exact h a ha
  · rw [iteratedFDeriv_const_of_ne hm]
    simpa using hM

#print axioms UB_add
#print axioms UB_neg
#print axioms UB_sub
#print axioms UB_const_parameter
end Hilbert18JetAdd
