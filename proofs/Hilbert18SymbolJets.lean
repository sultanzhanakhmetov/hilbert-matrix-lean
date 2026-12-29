import Hilbert18DividedSymbol
import DividedFrequencyJet
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
open Filter Set MeasureTheory
open scoped Topology
namespace Hilbert18SymbolJets
open ReferenceSymbolAnalytic Hilbert18DividedSymbol
set_option maxHeartbeats 1000000

theorem C_smooth (m : ℕ) : ContDiff ℝ m C :=
  contDiff_iff_contDiffAt.mpr (fun x => (C_analytic x).contDiffAt)

noncomputable def shifted (a : ℝ) (m : ℕ) (v : ℝ) : ℝ :=
  iteratedDeriv m C (a^2+v)

theorem shifted_deriv (a : ℝ) (m : ℕ) (v : ℝ) :
    HasDerivAt (shifted a m) (shifted a (m+1) v) v := by
  have H := (C_smooth (m+1)).differentiable_iteratedDeriv' m (a^2+v)
  have H' := H.hasDerivAt.comp v ((hasDerivAt_id v).const_add (a^2))
  simpa only [shifted,iteratedDeriv_succ,one_mul,mul_one] using H'

theorem D_as_shifted (a : ℝ) :
    D a = fun y => DividedFrequencyJet.divided (shifted a) 0 (y+(-a^2)) := by
  funext y
  rw [D_integral]
  unfold DividedFrequencyJet.divided shifted
  simp only [pow_zero,one_mul,iteratedDeriv_one]
  congr 1
  funext t
  rw [show y + -a ^ 2 = y-a^2 by ring]
  simp only [zero_add,iteratedDeriv_one]

theorem D_iterated (a y : ℝ) (m : ℕ) :
    iteratedDeriv m (D a) y = DividedFrequencyJet.divided (shifted a) m (y-a^2) := by
  rw [D_as_shifted,iteratedDeriv_comp_add_const]
  change iteratedDeriv m (DividedFrequencyJet.divided (shifted a) 0) (y+(-a^2)) = _
  rw [DividedFrequencyJet.divided_iterated (shifted a) (shifted_deriv a)]
  rfl

theorem D_deriv_uniform_compact (A B : ℝ) (hA : 0≤A) (hB : 0≤B) (m : ℕ) :
    ∃ M≥0, ∀ a∈Icc 0 A, ∀ y∈Icc 0 B, |iteratedDeriv m (D a) y|≤M := by
  let R:=2*A^2+B
  have HC : ContinuousOn (fun x:ℝ=>|iteratedDeriv (m+1) C x|) (Icc (-R) R) :=
    ((C_smooth (m+1)).continuous_iteratedDeriv' (m+1)).abs.continuousOn
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image HC
  refine ⟨max M 0,le_max_right _ _,?_⟩
  intro a ha y hy
  rw [D_iterated]
  apply DividedFrequencyJet.divided_bound (shifted a) (shifted_deriv a)
  intro v hv
  have ha2: a^2≤A^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (add_nonneg ha.1 hA)]
  have hy0 : 0≤y := hy.1
  have hav : |a^2+v|≤R := by
    have H1:=abs_add_le (a^2) v
    have H2:=abs_sub_le y 0 (a^2)
    simp only [sub_zero,zero_sub,abs_neg] at H2
    rw [abs_of_nonneg (sq_nonneg a)] at H1 H2
    rw [abs_of_nonneg hy0] at H2
    dsimp [R]
    linarith [hy.2]
  have Hv := abs_le.mp hav
  exact (hM (mem_image_of_mem _ Hv)).trans (le_max_left _ _)

#print axioms C_smooth
#print axioms shifted_deriv
#print axioms D_as_shifted
#print axioms D_iterated
#print axioms D_deriv_uniform_compact
end Hilbert18SymbolJets
