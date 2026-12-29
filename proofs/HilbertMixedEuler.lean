import HilbertWaveSmooth

open Filter Set
open scoped Topology
namespace HilbertMixedEuler
open HilbertWaveFrequency HilbertWaveMixed HilbertWaveSmooth HilbertTransfer
set_option maxHeartbeats 1000000

theorem normalized_euler (b a X : ℝ) (hX : 0<X) :
    (X:ℂ)^2*mixed b a 2 0 X+2*(X:ℂ)*mixed b a 1 0 X=
    -((a^2+1/4:ℝ):ℂ)*mixed b a 0 0 X := by
  have hz : (X:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hX.ne'
  have E1 : (X:ℂ)*(X:ℂ)^(expnt 1)=(X:ℂ)^(expnt 0) := by
    calc
      _ = (X:ℂ)^(1:ℂ)*(X:ℂ)^(expnt 1) := by rw [Complex.cpow_one]
      _ = _ := by rw [← Complex.cpow_add _ _ hz]; congr 1; simp [expnt]
  have E2 : (X:ℂ)^2*(X:ℂ)^(expnt 2)=(X:ℂ)^(expnt 0) := by
    calc
      _ = (X:ℂ)^(2:ℂ)*(X:ℂ)^(expnt 2) := by rw [← Complex.cpow_natCast]; norm_num
      _ = _ := by rw [← Complex.cpow_add _ _ hz]; congr 1; simp [expnt]
  have Hs : s a*(s a-1)+2*s a= -((a^2+1/4:ℝ):ℂ) := by
    unfold s
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  simp only [mixed,jet_zero,falling,one_mul,Nat.cast_zero,sub_zero,Nat.cast_one]
  calc
    _ = ((X:ℂ)^2*(X:ℂ)^(expnt 2))*(s a*(s a-1))*phase (Real.log (X/b)) a+
        2*((X:ℂ)*(X:ℂ)^(expnt 1))*s a*phase (Real.log (X/b)) a := by ring
    _ = (s a*(s a-1)+2*s a)*((X:ℂ)^(expnt 0)*phase (Real.log (X/b)) a) := by rw [E1,E2]; ring
    _ = _ := by rw [Hs]

#print axioms normalized_euler
end HilbertMixedEuler
