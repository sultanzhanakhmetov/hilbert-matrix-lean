import HilbertWaveMixed

open Filter Set
open scoped Topology
namespace HilbertWaveSmooth
open HilbertWaveFrequency HilbertWaveMixed HilbertTransfer
set_option maxHeartbeats 1000000

theorem jet_log_smooth (a : ℝ) (p l : ℕ) :
    ContDiff ℝ ⊤ (fun z => jet z p l a) := by
  induction p generalizing l with
  | zero =>
    have H : ContDiff ℝ ⊤ (fun z : ℝ => (z:ℂ)) := Complex.ofRealCLM.contDiff
    have H1 : ContDiff ℝ ⊤ (fun z : ℝ => ((z:ℂ)*Complex.I)^l) := (H.mul contDiff_const).pow l
    have H2 : ContDiff ℝ ⊤ (fun z => phase z a) := by
      unfold phase
      exact ((contDiff_const.mul H).mul contDiff_const).cexp
    exact H1.mul H2
  | succ p ih =>
    exact (contDiff_const.mul (ih l)).add (contDiff_const.mul (ih (l-1)))

theorem mixed_contDiffAt (b a : ℝ) (p l : ℕ) (x : ℝ) (hx : 0<x) (hb : 0<b) (m : ℕ) :
    ContDiffAt ℝ m (mixed b a p l) x := by
  have Hlog : ContDiffAt ℝ m (fun y : ℝ => Real.log (y/b)) x :=
    (Real.contDiffAt_log.mpr (div_ne_zero hx.ne' hb.ne')).comp x (contDiffAt_id.div_const _)
  exact (cpow_contDiffAt_pos (expnt p) x hx m).mul
    (((jet_log_smooth a p l).of_le (by simp : (m:WithTop ℕ∞)≤⊤)).contDiffAt.comp x Hlog)

theorem wave_mixed_commute (b a : ℝ) (p l : ℕ) (x : ℝ) (hx : 0<x) (hb : 0<b) :
    iteratedDeriv l (fun z => iteratedDeriv p (mixed b z 0 0) x) a=mixed b a p l x ∧
    iteratedDeriv p (fun y => iteratedDeriv l (fun z => mixed b z 0 0 y) a) x=mixed b a p l x := by
  constructor
  · simp_rw [mixed_spatial_iterated b _ 0 p x hx hb]
    exact mixed_frequency_iterated b a p l x
  · simp_rw [mixed_frequency_iterated b a 0 l]
    exact mixed_spatial_iterated b a l p x hx hb

theorem normalized_eq (b a x : ℝ) (hx : 0<x) (hb : 0<b) :
    mixed b a 0 0 x=(x:ℂ)^(-1/2:ℂ)*((x/b:ℝ):ℂ)^((a:ℂ)*Complex.I) := by
  simp only [mixed,expnt,Nat.cast_zero,sub_zero,jet,pow_zero,one_mul,phase]
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_ne_zero hx.ne' hb.ne')),
      ← Complex.ofReal_log (div_nonneg hx.le hb.le)]
  congr 2
  ring

#print axioms mixed_contDiffAt
#print axioms wave_mixed_commute
#print axioms normalized_eq
end HilbertWaveSmooth
