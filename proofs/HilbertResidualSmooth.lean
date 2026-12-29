import HilbertRealResidual
import HilbertInverseBasis

open Filter Set
open scoped Topology
namespace HilbertResidualSmooth
open HilbertRealResidual DividedFrequencyJet HilbertMixedDefect HilbertInverseBasis HilbertInverseBasisBound HilbertReciprocalSinc
set_option maxHeartbeats 1000000

theorem reResidual_smooth (b σ X : ℝ) (hX : 0<X) : ContDiff ℝ (⊤ : ℕ∞) (reResidual b σ X) := by
  have E : reResidual b σ X=reJet b σ X 0 := by
    funext a
    unfold reResidual reJet
    rw [defect_eq b a σ X hX]
  rw [E]
  apply contDiff_of_differentiable_iteratedDeriv
  intro m hm a
  have H : iteratedDeriv m (reJet b σ X 0)=reJet b σ X m := funext (fun z => reJet_iterated b z σ X m)
  rw [H]
  exact (reJet_hasDeriv b σ X m a).differentiableAt

theorem divResidual_smooth (b σ X : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (divResidual b σ X) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro m hm a
  have H : iteratedDeriv m (divResidual b σ X)=divided (imJet b σ X) m :=
    funext (fun z => divided_iterated (imJet b σ X) (imJet_hasDeriv b σ X) m z)
  rw [H]
  exact (divided_hasDeriv (imJet b σ X) (imJet_hasDeriv b σ X) m a).differentiableAt

theorem invEntry_smoothAt (d : Bool) (Y h L a : ℝ) (ha : |a*h|≤1) (m : ℕ) :
    ContDiffAt ℝ m (invEntry d Y h L) a := by
  have hF : ContDiffAt ℝ m (trig d L) a := (trig_smooth d L).contDiffAt.of_le (by exact_mod_cast (le_top : (m:ℕ∞)≤⊤))
  have hG : ContDiffAt ℝ m (fun z => recipSinc (z*h)) a := by
    have Hs : ContDiffAt ℝ m recipSinc (a*h) := (recip_smoothAt (a*h) ha).of_le (by exact_mod_cast (le_top : (m:ℕ∞)≤⊤))
    have Hi : ContDiffAt ℝ m (fun z : ℝ => z*h) a := contDiffAt_id.mul contDiffAt_const
    have HH := Hs.comp a Hi
    exact HH
  exact contDiffAt_const.mul (hF.mul hG)

theorem inverseBasis_entry_smoothAt (X L h a : ℝ) (ha : |a*h|≤1) (i j : Fin 2) (m : ℕ) :
    ContDiffAt ℝ m (fun z => inverseBasis X L h z i j) a := by
  fin_cases i <;> fin_cases j
  · exact (invEntry_smoothAt true (X+1) h L a ha m).neg
  · exact invEntry_smoothAt true X h (L+h) a ha m
  · exact invEntry_smoothAt false (X+1) h L a ha m
  · exact (invEntry_smoothAt false X h (L+h) a ha m).neg

#print axioms reResidual_smooth
#print axioms divResidual_smooth
#print axioms inverseBasis_entry_smoothAt
end HilbertResidualSmooth
