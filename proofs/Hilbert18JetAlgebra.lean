import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Tactic
open Set Finset
namespace Hilbert18JetAlgebra

/-- Parameter-uniform full derivatives on a compact real interval. -/
def UB (P : Set ℝ) (s : Set ℝ) (F : ℝ → ℝ → ℝ) : Prop :=
  (∀ a∈P, ∀ x∈s, ∀ m:ℕ, ContDiffAt ℝ m (F a) x) ∧
  ∀ m : ℕ, ∃ M≥0, ∀ a∈P, ∀ x∈s, ‖iteratedFDeriv ℝ m (F a) x‖≤M

theorem UB.mul {P s : Set ℝ} {F G : ℝ→ℝ→ℝ} (hs : UniqueDiffOn ℝ s)
    (hF : UB P s F) (hG : UB P s G) :
    UB P s (fun a x=>F a x*G a x) := by
  constructor
  · intro a ha x hx m
    exact (hF.1 a ha x hx m).mul (hG.1 a ha x hx m)
  · intro m
    choose CF hCF BF using hF.2
    choose CG hCG BG using hG.2
    let M := ∑ i∈range (m+1), (m.choose i:ℝ)*CF i*CG (m-i)
    have hM:0≤M:=sum_nonneg (fun i hi=>mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCF i)) (hCG (m-i)))
    refine ⟨M,hM,?_⟩
    intro a ha x hx
    have hf : ContDiffOn ℝ m (F a) s := fun t ht=>(hF.1 a ha t ht m).contDiffWithinAt
    have hg : ContDiffOn ℝ m (G a) s := fun t ht=>(hG.1 a ha t ht m).contDiffWithinAt
    have H:=norm_iteratedFDerivWithin_mul_le hf hg hs hx (n:=m) (by simp)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs ((hF.1 a ha x hx m).mul (hG.1 a ha x hx m)) hx] at H
    refine H.trans ?_
    apply sum_le_sum
    intro i hi
    rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hF.1 a ha x hx i) hx,
      iteratedFDerivWithin_eq_iteratedFDeriv hs (hG.1 a ha x hx (m-i)) hx]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (BF i a ha x hx) (by positivity))
      (BG (m-i) a ha x hx) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hCF i))

theorem UB.of_fixed {P s : Set ℝ} {f : ℝ→ℝ} (hs : UniqueDiffOn ℝ s) (hc : IsCompact s)
    (hf : ∀ x∈s, ∀ n:ℕ, ContDiffAt ℝ n f x) :
    UB P s (fun _=>f) := by
  refine ⟨fun a ha x hx m=>hf x hx m,?_⟩
  intro m
  have Hd : ContDiffOn ℝ m f s := fun x hx=>(hf x hx m).contDiffWithinAt
  have H : ContinuousOn (fun x=>‖iteratedFDerivWithin ℝ m f s x‖) s :=
    (Hd.continuousOn_iteratedFDerivWithin (by simp) hs).norm
  obtain ⟨M,HM⟩ := hc.bddAbove_image H
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro a ha x hx
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hs (hf x hx m) hx]
  exact (HM (mem_image_of_mem _ hx)).trans (le_max_left _ _)

#print axioms UB.mul
#print axioms UB.of_fixed
end Hilbert18JetAlgebra
