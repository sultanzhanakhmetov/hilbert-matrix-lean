import HilbertWaveSumError
import HilbertOscillatoryPairing
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
open Filter Set Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace HilbertLeadingSum
open HilbertWaveSumError HilbertFixedWave HilbertWaveDensity HilbertWaveFrequency HilbertOscillatoryPairing
  HilbertTailFinal HilbertActualTailOperator HilbertLogCellPartition
set_option maxHeartbeats 1500000

noncomputable def angle (a α N:ℝ):ℝ := Complex.arg (B α a)+a*Real.log N

theorem lead_phase (a α:ℝ) (n j:ℕ) (hN:1≤anchor α n) :
    leadReal α a (n+j)=2*‖B α a‖*Real.cos (a*t (anchor α n) j+angle a α (anchor α n)) := by
  let N:=anchor α n
  have hp:0<N:=by dsimp [N];linarith
  have hX:0<X N j:=by unfold X;positivity
  have HX:HilbertWaveLemma.X α (n+j)=X N j:=by rw [anchor_X];unfold HilbertWaveLemma.X HilbertActualWaveError.X;push_cast;ring
  have Ht : t N j=Real.log (X N j)-Real.log N:=by unfold t HilbertMidpointGeometry.node;rw [Real.log_div hX.ne' hp.ne']
  have H : B α a * phase (Real.log (HilbertWaveLemma.X α (n+j))) a =
      (‖B α a‖:ℂ)*Complex.exp (((a*t N j+angle a α N:ℝ):ℂ)*Complex.I) := by
    rw [HX]
    calc
      _ = ((‖B α a‖:ℂ)*Complex.exp ((Complex.arg (B α a):ℂ)*Complex.I))*phase (Real.log (X N j)) a := by rw [Complex.norm_mul_exp_arg_mul_I]
      _ = _ := by
        unfold phase angle
        rw [mul_assoc,← Complex.exp_add]
        congr 2
        push_cast
        rw [Ht]
        push_cast
        ring
  unfold leadReal leading
  rw [H,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.add_re,Complex.add_im]
  dsimp [N]
  ring

theorem leading_pair (a α η D:ℝ) (hη:0<η) (hD:0≤D) (q q1 q2:ℝ→ℝ)
    (Hq:∀ t≥0,|q t|≤D*Real.exp (-η*t) ∧ |q1 t|≤D*Real.exp (-η*t) ∧ |q2 t|≤D*Real.exp (-η*t))
    (Hq1:∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t)
    (Hq2:∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t)
    (n:ℕ) (hN:1≤anchor α n) :
    let N:=anchor α n
    let s:=fun j:ℕ=>leadReal α a (n+j)*q (t N j)/X N j
    Summable s ∧
    |(∑' j:ℕ,s j)-2*‖B α a‖*(∫ t in Ioi (0:ℝ),q t*Real.cos (a*t+angle a α N))|≤
      104*‖B α a‖*D*(1+|a|+a^2)/N^2 := by
  let N:=anchor α n
  let k:=2*‖B α a‖
  let b:=angle a α N
  obtain ⟨HS,HE⟩:=cos_pairing a b η D hη hD q q1 q2 Hq Hq1 Hq2 N hN
  have E (j:ℕ) : leadReal α a (n+j)*q (t N j)/X N j=k*(q (t N j)*Real.cos (a*t N j+b)/X N j) := by
    rw [lead_phase a α n j hN];dsimp [k,b];ring
  change Summable (fun j:ℕ=>leadReal α a (n+j)*q (t N j)/X N j) ∧ |(∑' j:ℕ,leadReal α a (n+j)*q (t N j)/X N j)-k*(∫ t in Ioi (0:ℝ),q t*Real.cos (a*t+b))|≤_
  simp_rw [E]
  refine ⟨HS.mul_left k,?_⟩
  rw [tsum_mul_left,← mul_sub,abs_mul,abs_of_nonneg (by dsimp [k];positivity)]
  rw [abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left HE (show 0≤k by dsimp [k];positivity)).trans_eq (by dsimp [k,N];ring)

#print axioms lead_phase
#print axioms leading_pair
end HilbertLeadingSum
