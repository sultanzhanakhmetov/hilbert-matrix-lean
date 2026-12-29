import HilbertWaveFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Topology ComplexConjugate
namespace HilbertRecurrenceSpan
set_option maxHeartbeats 1000000

def solves (r s : ℕ→ℂ) (f : ℕ→ℂ) : Prop :=
  ∀ k, f (k+2)=r k*f (k+1)+s k*f k

theorem solves_linComb (r s : ℕ→ℂ) (f g : ℕ→ℂ) (hf : solves r s f) (hg : solves r s g) (c d : ℂ) :
    solves r s (fun k => c*f k+d*g k) := by
  intro k
  change c*f (k+2)+d*g (k+2)=r k*(c*f (k+1)+d*g (k+1))+s k*(c*f k+d*g k)
  rw [hf k,hg k]
  ring

theorem solves_unique (r s : ℕ→ℂ) (f g : ℕ→ℂ) (hf : solves r s f) (hg : solves r s g)
    (h0 : f 0=g 0) (h1 : f 1=g 1) : f=g := by
  have H (n : ℕ) : f n=g n ∧ f (n+1)=g (n+1) := by
    induction n with
    | zero => exact ⟨h0,h1⟩
    | succ n ih =>
      refine ⟨ih.2,?_⟩
      rw [show n+1+1=n+2 by omega,hf n,hg n,ih.1,ih.2]
  exact funext (fun n => (H n).1)

theorem determinant_nonzero (r s : ℕ→ℂ) (f g : ℕ→ℂ) (hf : solves r s f) (hg : solves r s g)
    (hind : ∀ c d : ℂ, (∀ k, c*f k+d*g k=0) → c=0 ∧ d=0) :
    f 0*g 1-g 0*f 1≠0 := by
  intro H
  have hzero : solves r s (fun _ => 0) := by intro k; simp
  have hrow (n : ℕ) (hn : n=0 ∨ n=1) : f n=0 ∧ g n=0 := by
    have E0 : g n*f 0-f n*g 0=0 := by
      rcases hn with rfl|rfl
      · ring
      · linear_combination H
    have E1 : g n*f 1-f n*g 1=0 := by
      rcases hn with rfl|rfl
      · linear_combination -H
      · ring
    have hEq := solves_unique r s _ _ (solves_linComb r s f g hf hg (g n) (-f n)) hzero
      (by linear_combination E0) (by linear_combination E1)
    have H' := hind (g n) (-f n) (congrFun hEq)
    exact ⟨neg_eq_zero.mp H'.2,H'.1⟩
  have H0 := hrow 0 (Or.inl rfl)
  have H1 := hrow 1 (Or.inr rfl)
  have E := solves_unique r s f (fun _ => 0) hf hzero H0.1 H1.1
  have HF := hind 1 0 (fun k => by rw [congrFun E k]; simp)
  exact one_ne_zero HF.1

theorem solves_span (r s : ℕ→ℂ) (f g q : ℕ→ℂ) (hf : solves r s f) (hg : solves r s g) (hq : solves r s q)
    (hdet : f 0*g 1-g 0*f 1≠0) :
    ∃ c d : ℂ, ∀ k, q k=c*f k+d*g k := by
  let δ := f 0*g 1-g 0*f 1
  let c := (q 0*g 1-g 0*q 1)/δ
  let d := (f 0*q 1-q 0*f 1)/δ
  have H0 : q 0=c*f 0+d*g 0 := by
    unfold c d
    have hδ : δ≠0 := hdet
    field_simp [hδ]
    unfold δ
    ring
  have H1 : q 1=c*f 1+d*g 1 := by
    unfold c d
    have hδ : δ≠0 := hdet
    field_simp [hδ]
    unfold δ
    ring
  exact ⟨c,d,congrFun (solves_unique r s q _ hq (solves_linComb r s f g hf hg c d) H0 H1)⟩

#print axioms solves_unique
#print axioms determinant_nonzero
#print axioms solves_span
end HilbertRecurrenceSpan
