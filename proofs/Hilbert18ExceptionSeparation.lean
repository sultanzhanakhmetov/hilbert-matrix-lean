import Hilbert18ExceptionAsymptotic
import Hilbert18XiIncrement
open Filter Set Finset
open scoped Topology
namespace Hilbert18ExceptionSeparation
open Hilbert18ExceptionAsymptotic Hilbert18RankPhaseApprox Hilbert18XiIncrement HilbertPivotLogBounds HilbertPivotColumn HilbertTailFinal
set_option maxHeartbeats 1200000

theorem xi_separation (α ε C:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1) (hC:0<C):
    ∃ n0:ℕ,∀ n≥n0,∀ k>n,
      C/(anchor α n)^2+C/(anchor α k)^2<
      Xi α ε (Real.log (anchor α k))-Xi α ε (Real.log (anchor α n)) := by
  obtain ⟨c,hc,H⟩:=xi_increment α ε ha hε hε1
  let G:=fun n:ℕ=>Xi α ε (Real.log (anchor α n))
  let E:=fun n:ℕ=>C/(anchor α n)^2
  have HN:∀ᶠ n:ℕ in atTop, max 1 (2*C/c+1)≤anchor α n:=(anchor_tendsto α).eventually_ge_atTop _
  obtain ⟨n0,H0⟩:=eventually_atTop.mp (H.and HN)
  refine ⟨n0,separation_from_increments G E n0 ?_ ?_⟩
  · intro n hn
    have HH:0<anchor α n:=lt_of_lt_of_le (by norm_num : 0<(1:ℝ)) ((le_max_left _ _).trans (H0 n hn).2)
    exact (div_pos hc HH).trans_le (H0 n hn).1
  · intro n hn k hk
    have hN:1≤anchor α n:=(le_max_left _ _).trans (H0 n hn).2
    have hp:0<anchor α n:=by linarith
    have hNk:anchor α n≤anchor α k:=by unfold anchor HilbertActualWaveError.X;push_cast;linarith [show (n:ℝ)≤k by exact_mod_cast hk.le]
    have Hsq:(anchor α n)^2≤(anchor α k)^2:=pow_le_pow_left₀ hp.le hNk 2
    have Hsmall:2*C/(anchor α n)^2<c/anchor α n:=by
      have H:2*C/c+1≤anchor α n:=(le_max_right _ _).trans (H0 n hn).2
      have HH:2*C<c*anchor α n:=by
        have H1:2*C/c<anchor α n:=by linarith
        exact (div_lt_iff₀ hc).mp H1 |>.trans_eq (mul_comm _ _)
      rw [show c/anchor α n=(c*anchor α n)/(anchor α n)^2 by field_simp [hp.ne']]
      exact div_lt_div_of_pos_right HH (sq_pos_of_pos hp)
    change C/(anchor α n)^2+C/(anchor α k)^2 < _
    have Hle:=div_le_div_of_nonneg_left hC.le (sq_pos_of_pos hp) Hsq
    exact ((add_le_add_left Hle _).trans_eq (by ring)).trans_lt (Hsmall.trans_le (H0 n hn).1)

#print axioms xi_separation
end Hilbert18ExceptionSeparation
