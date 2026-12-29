import Hilbert18BarnesActualC
import HilbertBelowTheorem6
open Filter Set
open scoped Topology
namespace Hilbert18BarnesBelow
open Hilbert18BarnesActualC Hilbert18BarnesAlgebra HilbertBelowMain HilbertBelowCentered HilbertBelowKernel HilbertStatement HilbertTailFinal
set_option maxHeartbeats 500000

theorem below_closed (β α:ℝ)(hb0:-1<β)(hb1:β<1)(hα:1/2≤α):
    let d:=Real.arccos β/Real.pi
    Tendsto (fun n:ℕ=>detHilbert n α β/((anchor α n)^(w0 d)*Real.exp (coeffLog d (α-1/2)))) atTop (𝓝 1):=by
  let d:=Real.arccos β/Real.pi
  have hd:0<d:=div_pos (Real.arccos_pos.mpr hb1) Real.pi_pos
  have hd1:d<1:=by
    unfold d
    apply (div_lt_one Real.pi_pos).mpr
    have H:=Real.arccos_le_pi β
    by_contra! hc
    have HE:Real.arccos β=Real.pi:=le_antisymm H hc
    have HE2:=Real.cos_arccos hb0.le hb1.le
    rw [HE,Real.cos_pi] at HE2
    linarith
  have H:=below_main_beta β α hb0 hb1 hα
  dsimp only at H
  rw [C_closed _ α hd hd1 hα] at H
  exact H

#print axioms below_closed
end Hilbert18BarnesBelow
