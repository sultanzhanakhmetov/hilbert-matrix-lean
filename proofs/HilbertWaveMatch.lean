import HilbertDarbouxInterior
import HilbertOscillatingWaves
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertWaveMatch
open HilbertDarbouxInterior HilbertDarbouxMatching HilbertUnknownDarboux HilbertOscillatingWaves HilbertComplexSolution HilbertComplexError HilbertWaveFrequency
set_option maxHeartbeats 1000000

/-- Once the centered Darboux coefficient is identified, the full exact
uniform growing-frequency wave formula follows from the proved transfer theorem. -/
theorem wave_match_of_darboux (α : ℝ) (hα : 0<α)
    (hD : ∀ a>0, Tendsto (fun n : ℕ => w (α/2) n*(DualHahnCore.q α (a^2) n:ℂ)-
      (amplitude α a*z (α/2) a n+conj (amplitude α a)*conj (z (α/2) a n))) atTop (𝓝 0)) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ j : ℕ in atTop,
      (∀ a : ℝ, |a|≤2*((j:ℝ)+α/2)^(1/8:ℝ) → ∀ m≤5,
        ‖iteratedDeriv m (error ((j:ℝ)+α/2) ((α-1)/2)) a‖≤
          C*(1+|a|)^5/((j:ℝ)+α/2)^2) ∧
      (∀ a : ℝ, error ((j:ℝ)+α/2) ((α-1)/2) (-a)=conj (error ((j:ℝ)+α/2) ((α-1)/2) a)) ∧
      (∀ a : ℝ, 0<a → a≤2*((j:ℝ)+α/2)^(1/8:ℝ) →
        (DualHahnCore.q α (a^2) j:ℂ)=
          amplitude α a*sol ((j:ℝ)+α/2) ((α-1)/2) 0 a+
          conj (amplitude α a)*conj (sol ((j:ℝ)+α/2) ((α-1)/2) 0 a)) := by
  let σ := (α-1)/2
  obtain ⟨C,hC,H⟩ := growing_waves σ
  have ht : Tendsto (fun N : ℕ => (N:ℝ)+α/2) atTop atTop :=
    tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop
  refine ⟨C,hC,?_⟩
  filter_upwards [ht.eventually H] with j hj
  refine ⟨hj.1,hj.2.1,?_⟩
  intro a ha hwin
  let b : ℝ := (j:ℝ)+α/2
  let f := fun k => sol b σ k a
  have hb : 0<b := by dsimp [b]; positivity
  have hwin' : |a|≤2*b^(1/8:ℝ) := by rw [abs_of_pos ha];exact hwin
  have hf : HilbertRecurrenceSpan.solves (rr α a j) (ss α j) f :=
    growing_solves α a hα j f (hj.2.2.2.2 a hwin')
  have hfc := conj_solves α a j f hf
  have hq := q_solves α a hα j
  have hfa := hj.2.2.2.1 a hwin' ha.ne'
  have hD' : Tendsto (fun k : ℕ => w b k*(DualHahnCore.q α (a^2) (j+k):ℂ)-
      (amplitude α a*z b a k+conj (amplitude α a)*conj (z b a k))) atTop (𝓝 0) := by
    have HH := (tendsto_add_atTop_iff_nat j).2 (hD a ha)
    convert HH using 1
    funext k
    have E : α/2+((j+k:ℕ):ℝ)=b+(k:ℝ) := by dsimp [b];push_cast;ring
    simp only [w,z,Nat.add_comm k j,E]
  have Hmatch := darboux_match b a hb ha _ _ f _ (amplitude α a) hf hfc hq hfa hD'
  simpa [f,b,σ] using Hmatch 0

theorem wave_match_interior (α : ℝ) (hα : 1/2<α) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ j : ℕ in atTop,
      (∀ a : ℝ, |a|≤2*((j:ℝ)+α/2)^(1/8:ℝ) → ∀ m≤5,
        ‖iteratedDeriv m (error ((j:ℝ)+α/2) ((α-1)/2)) a‖≤
          C*(1+|a|)^5/((j:ℝ)+α/2)^2) ∧
      (∀ a : ℝ, error ((j:ℝ)+α/2) ((α-1)/2) (-a)=conj (error ((j:ℝ)+α/2) ((α-1)/2) a)) ∧
      (∀ a : ℝ, 0<a → a≤2*((j:ℝ)+α/2)^(1/8:ℝ) →
        (DualHahnCore.q α (a^2) j:ℂ)=
          amplitude α a*sol ((j:ℝ)+α/2) ((α-1)/2) 0 a+
          conj (amplitude α a)*conj (sol ((j:ℝ)+α/2) ((α-1)/2) 0 a)) :=
  wave_match_of_darboux α (by linarith) (fun a ha => centered_darboux_interior α a hα ha)

#print axioms wave_match_of_darboux
#print axioms wave_match_interior
end HilbertWaveMatch
