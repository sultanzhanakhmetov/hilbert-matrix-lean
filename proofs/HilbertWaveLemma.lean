import HilbertDarbouxBoundary
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertWaveLemma
open HilbertDarbouxBoundary HilbertWaveMatch HilbertDarbouxInterior HilbertComplexError HilbertComplexSolution HilbertWaveFrequency
set_option maxHeartbeats 1000000

noncomputable def X (α : ℝ) (j : ℕ) : ℝ := (j:ℝ)+α/2
noncomputable def E (α : ℝ) (j : ℕ) : ℝ→ℂ := error (X α j) ((α-1)/2)
noncomputable def principal (α a : ℝ) (j : ℕ) :=
    amplitude α a*phase (Real.log (X α j)) a*(1+E α j a)

/-- Lemma 4.1, with the error defined by the proved inverse-product construction.
The estimate holds on the slightly larger frequency interval based on X_j. -/
theorem wave_lemma (α : ℝ) (hα : 1/2≤α) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ j : ℕ in atTop,
      (∀ a : ℝ, |a|≤2*(X α j)^(1/8:ℝ) → ∀ m≤5,
        ‖iteratedDeriv m (E α j) a‖≤C*(1+|a|)^5/(X α j)^2) ∧
      (∀ a : ℝ,E α j (-a)=conj (E α j a)) ∧
      (∀ a : ℝ,0<a → a≤2*(X α j)^(1/8:ℝ) →
        (DualHahnCore.q α (a^2) j:ℂ)=
        ((1/Real.sqrt (X α j):ℝ):ℂ)*(principal α a j+conj (principal α a j))) := by
  have hα0 : 0<α := by linarith
  obtain ⟨C,hC,H⟩ := wave_match_of_darboux α hα0 (fun a ha=>centered_darboux α a hα ha)
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with j hj
  refine ⟨hj.1,hj.2.1,?_⟩
  intro a ha hawin
  have hx : 0<X α j := by dsimp [X];positivity
  have HM := hj.2.2 a ha hawin
  change (DualHahnCore.q α (a^2) j:ℂ)=
          amplitude α a*sol (X α j) ((α-1)/2) 0 a+
          conj (amplitude α a)*conj (sol (X α j) ((α-1)/2) 0 a) at HM
  rw [HM,sol_start _ _ _ hx]
  unfold principal E
  simp only [map_mul, map_add, map_one,conj_ofReal]
  ring

#print axioms wave_lemma
end HilbertWaveLemma
