import HilbertSignConsequences
namespace HilbertSignBeta
open HilbertStatement HilbertSignConsequences
theorem sign_beta (α β:ℝ) (hα:1/2≤α) (hβ:1<β) :
    (∀ m:ℕ,∃ n≥m,0<detHilbert n α β) ∧
    (∀ m:ℕ,∃ n≥m,detHilbert n α β<0) := by
  have H:=sign_subseq (frequency β) α (frequency_pos hβ) hα
  rwa [frequency_cosh hβ] at H
#print axioms sign_beta
end HilbertSignBeta
