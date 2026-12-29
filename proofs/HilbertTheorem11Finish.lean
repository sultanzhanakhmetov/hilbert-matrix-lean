import HilbertAmplitudeEquality
open Filter Complex
open scoped Topology
namespace HilbertTheorem11Finish
open HilbertStatement HilbertWaveFrequency HilbertTailFinal HilbertPivotLogBounds HilbertAmplitudeEquality HilbertRawAmplitude
set_option maxHeartbeats 1000000

theorem real_phase (α a β N:ℝ) :
    (complexAmplitude α a β*phase (Real.log N) a).re=
      A α a β*Real.cos (a*Real.log N+theta α a β) := by
  let z:=complexAmplitude α a β
  have H:=Complex.norm_mul_exp_arg_mul_I z
  unfold A theta
  change (z*phase (Real.log N) a).re=‖z‖*Real.cos (a*Real.log N+z.arg)
  calc
    _ = (((‖z‖:ℂ)*Complex.exp ((z.arg:ℂ)*I))*phase (Real.log N) a).re := by rw [H]
    _ = (((‖z‖:ℂ)*Complex.exp (((a*Real.log N+z.arg:ℝ):ℂ)*I))).re := by
      unfold phase
      rw [mul_assoc,← Complex.exp_add]
      congr 3
      push_cast
      ring
    _ = _ := by rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero];rw [Complex.exp_re];simp

theorem finish
    (Hraw : ∀ (a α:ℝ),0<a → 1/2≤α → ∃ C>0,∀ᶠ n:ℕ in atTop,
      let N:=anchor α n
      |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-
        (rawAmplitude a α*phase (Real.log N) a).re|≤C/N^2) : Theorem11 := by
  intro α β hα hβ
  let a:=frequency β
  have ha:0<a:=frequency_pos hβ
  have Hb:Real.cosh (Real.pi*a)=β:=frequency_cosh hβ
  refine ⟨amplitude_pos hα ha (by linarith),?_⟩
  obtain ⟨C,hC,H⟩:=Hraw a α ha hα
  have HH : ∀ᶠ n:ℕ in atTop, 0<anchor α n ∧
      |(anchor α n)^(-exponent a)*detHilbert n α β-
        A α a β*Real.cos (a*Real.log (anchor α n)+theta α a β)|≤C/(anchor α n)^2 := by
    filter_upwards [H,(anchor_tendsto α).eventually_ge_atTop 1] with n hn hN
    dsimp only at hn
    rw [amplitude_eq a α ha,Hb,real_phase] at hn
    exact ⟨by linarith,hn⟩
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HH
  refine ⟨C,hC.le,n0,?_⟩
  intro n hn
  have Hn:=H0 n hn
  have Eq : anchor α n=(n:ℝ)+(α-1)/2 := by unfold anchor HilbertActualWaveError.X;ring
  rw [Eq] at Hn
  exact Hn

#print axioms real_phase
#print axioms finish
end HilbertTheorem11Finish
