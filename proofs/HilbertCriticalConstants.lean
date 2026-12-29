import HilbertStatement
import PositiveHilbertFactor
import FourierPair
open Set MeasureTheory Filter
open scoped Topology
namespace HilbertCriticalConstants
open HilbertStatement PositiveHilbertFactor
set_option maxHeartbeats 1000000

noncomputable def Lcrit : ℝ :=
    v0 0*(Real.log 4+Real.eulerMascheroniConstant)+
      (∫ t in Ioi (0:ℝ),v 0 t/(2*Real.sinh (t/2))-(if t<1 then v0 0/t else 0))+
      (1/4)*Real.log (Real.pi^2/8)+Qv 0

noncomputable def Tcrit (b:ℝ) : ℝ :=
    (1/2)/Real.sqrt (Real.pi^2/8)*Real.exp (Lcrit+J 0 b+∫ t in Ioi (0:ℝ),v 0 t*Real.exp (-t/2))

theorem critical_h : hX 0 0=Real.pi^2/8 := by
  unfold hX sd c
  norm_num
  ring

theorem critical_hY : hY 0 0=Real.pi^2/8 := by simp [hY,critical_h]

theorem Tcrit_pos (b:ℝ) : 0<Tcrit b := by
  unfold Tcrit
  positivity

theorem critical_v (t:ℝ) (ht:0<t) :
    v 0 t=2*Real.exp (-t)*Real.sinh (t/4)^2/(t*Real.sinh t) := by
  rw [v_hyperbolic 0 t ht]
  simp only [zero_mul,Real.cos_zero]
  have hs:0<Real.sinh (t/2):=Real.sinh_pos_iff.mpr (by linarith)
  have hs':0<Real.sinh t:=Real.sinh_pos_iff.mpr ht
  have H1 : Real.sinh t=2*Real.sinh (t/2)*Real.cosh (t/2) := by
    rw [show t=t/2+t/2 by ring,Real.sinh_add]
    ring
  have H2 : Real.cosh (t/2)-1=2*Real.sinh (t/4)^2 := by
    rw [show t/2=t/4+t/4 by ring,Real.cosh_add]
    nlinarith [Real.cosh_sq_sub_sinh_sq (t/4)]
  field_simp [ht.ne',hs.ne',hs'.ne']
  rw [H1]
  have H3 : Real.cosh (t/2)=1+2*Real.sinh (t/4)^2:=by linarith
  rw [H3]
  ring

theorem below_exponent (β:ℝ) :
    let d:=Real.arccos β/Real.pi
    1/8-d^2/2+d-1/2 = -Real.arcsin β/(2*Real.pi)-(Real.arcsin β)^2/(2*Real.pi^2) := by
  dsimp only
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  field_simp [Real.pi_ne_zero]
  <;> ring

#print axioms critical_h
#print axioms critical_hY
#print axioms Tcrit_pos
#print axioms critical_v
#print axioms below_exponent
end HilbertCriticalConstants
