import Hilbert18HYJets
import Hilbert18JetTransfer
import Hilbert18UniformFlat
open Set
namespace Hilbert18AwayJets
open Hilbert18JetAlgebra Hilbert18JetAdd Hilbert18JetCompose Hilbert18JetTransfer
open Hilbert18HYJets Hilbert18UniformSymbol PositiveHilbertFactor
open ReferenceSymbolAnalytic HilbertCriticalSymbol HilbertWFlat HilbertReciprocalCoercivity

theorem HY_eq_nonnegative (a y : ℝ) (ha : 0≤a) (hy : 0≤y) : HY a y=hY a y := by
  rcases eq_or_lt_of_le ha with h|h
  · rw [← h];exact HY_eq_zero y hy
  · exact HY_eq a y h hy

theorem Hrec_UB (A r : ℝ) (hA : 0≤A) (hr : 0<r) (hr4 : r<4) :
    UB (Icc 0 A) (Icc r 4) (fun a x=>HY a (yOf x)) := by
  have Hrec : UB (Icc 0 A) (Icc r 4) (fun _=>yOf) := by
    apply UB.of_fixed (uniqueDiffOn_Icc hr4) isCompact_Icc
    intro x hx m
    unfold yOf
    exact ((analyticAt_id.inv (hr.trans_le hx.1).ne').sub analyticAt_const).contDiffAt
  apply UB_comp (uniqueDiffOn_Icc hr4) (uniqueDiffOn_Icc (inv_pos.mpr hr)) Hrec
    (HY_UB A r⁻¹ hA (inv_pos.mpr hr))
  intro a ha x hx
  refine ⟨yOf_nonneg x (hr.trans_le hx.1) hx.2,?_⟩
  unfold yOf
  linarith [(inv_le_inv₀ (hr.trans_le hx.1) hr).2 hx.1]

theorem Hrec_lower (A : ℝ) (hA : 0≤A) :
    ∃ l>0, ∀ a∈Icc 0 A, ∀ x∈Ioc (0:ℝ) 4, l≤HY a (yOf x) := by
  obtain ⟨l,u,hl,H⟩:=hY_uniform_bounds A hA
  refine ⟨l,hl,?_⟩
  intro a ha x hx
  rw [HY_eq_nonnegative a _ ha.1 (yOf_nonneg x hx.1 hx.2)]
  exact (H a ha _).1

theorem m_away_UB (A r : ℝ) (hA : 0≤A) (hr : 0<r) (hr4 : r<4) :
    UB (Icc 0 A) (Icc r 4) m := by
  obtain ⟨l,hl,H⟩:=Hrec_lower A hA
  have hs:=uniqueDiffOn_Icc hr4
  have HB := UB_inv hs (Hrec_UB A r hA hr hr4) hl (fun a ha x hx=>H a ha x ⟨hr.trans_le hx.1,hx.2⟩)
  apply UB_congr hs HB
  · intro a ha x hx n
    have hun : ContDiffAt ℝ n (U a) x := by
      rcases eq_or_lt_of_le ha.1 with h|h
      · rw [← h];exact (U_analytic_zero x (hr.trans_le hx.1) hx.2).contDiffAt
      · exact (U_analytic a x h (hr.trans_le hx.1) hx.2).contDiffAt
    exact hun.neg.exp
  · intro a ha x hx
    have hx0:=hr.trans_le hx.1
    have hp:=hl.trans_le (H a ha x ⟨hx0,hx.2⟩)
    simp [m,U,not_le_of_gt hx0,Real.exp_neg,Real.exp_log hp]

theorem C0_UB (A : ℝ) (s : Set ℝ) (hA : 0≤A) :
    UB (Icc 0 A) s (fun a _=>C0 a) := by
  apply UB_const_parameter (A^2+1/4) (by positivity)
  intro a ha
  rw [abs_of_nonneg (show 0≤C0 a from by unfold C0;positivity)]
  unfold C0
  nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (add_nonneg ha.1 hA)]

theorem CU_UB (A r R : ℝ) (hA : 0≤A) (hrR : r<R) :
    UB (Icc 0 A) (Icc r R) (fun a x=>C0 a*x) :=
  (C0_UB A _ hA).mul (uniqueDiffOn_Icc hrR)
    (UB.of_fixed (uniqueDiffOn_Icc hrR) isCompact_Icc (fun x hx n=>contDiffAt_id))

theorem W_away_UB (A r : ℝ) (hA : 0≤A) (hr : 0<r) (hr4 : r<4) :
    UB (Icc 0 A) (Icc r 4) Wspec := by
  have hs:=uniqueDiffOn_Icc hr4
  have H := UB_add (UB_sub (m_away_UB A r hA hr hr4)
    (UB_const_parameter 1 zero_le_one (f:=fun _=>1) (P:=Icc 0 A) (s:=Icc r 4) (by simp)))
    (CU_UB A r 4 hA hr4)
  apply UB_congr hs H
  · intro a ha x hx n
    have hx':x∈Icc (0:ℝ) 4:=⟨hr.le.trans hx.1,hx.2⟩
    rcases eq_or_lt_of_le ha.1 with h|h
    · rw [← h]; exact HilbertCriticalWFlat.Wspec_smoothAt_crit n x hx'
    · exact Wspec_smoothAt a h n x hx'
  · intro a ha x hx
    simp [Wspec,m,not_le_of_gt (hr.trans_le hx.1)]

#print axioms HY_eq_nonnegative
#print axioms Hrec_UB
#print axioms Hrec_lower
#print axioms m_away_UB
#print axioms C0_UB
#print axioms CU_UB
#print axioms W_away_UB
end Hilbert18AwayJets
