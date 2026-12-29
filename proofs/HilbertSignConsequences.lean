import HilbertTheorem11
import HilbertLogPhaseDensity
open Filter Complex Set
open scoped Topology
namespace HilbertSignConsequences
open HilbertStatement HilbertTailFinal HilbertPivotLogBounds HilbertWaveFrequency
  HilbertLogPhaseDensity HilbertRawAmplitude HilbertAmplitudeEquality HilbertRawMain
set_option maxHeartbeats 1000000

theorem anchor_phase_subsequence (α a θ:ℝ) (hα:1/2≤α) (ha:0<a) :
    ∃ k:ℕ→ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n=>phase (Real.log (anchor α (k n))) a) atTop (𝓝 (Complex.exp ((θ:ℂ)*I))) := by
  let b:=(α+1)/2
  have hb:0<b:=by dsimp [b];linarith
  obtain ⟨k,hk,H⟩:=log_phase_subsequence b a θ hb ha
  refine ⟨fun n=>k n+1,tendsto_atTop_mono (fun n=>Nat.le_add_right _ _) hk,?_⟩
  convert H using 1
  funext n
  congr 2
  unfold anchor HilbertActualWaveError.X b
  push_cast
  ring

theorem phase_limit_pos (z:ℂ) :
    z*Complex.exp ((-z.arg:ℂ)*I)=(‖z‖:ℂ) := by
  have H:=Complex.norm_mul_exp_arg_mul_I z
  conv_lhs => lhs; rw [← H]
  rw [mul_assoc,← Complex.exp_add]
  rw [show (z.arg:ℂ)*I+(-z.arg:ℂ)*I=0 by push_cast;ring,Complex.exp_zero,mul_one]

theorem phase_limit_neg (z:ℂ) :
    z*Complex.exp (((Real.pi-z.arg:ℝ):ℂ)*I)=-(‖z‖:ℂ) := by
  rw [show (((Real.pi-z.arg:ℝ):ℂ)*I)=(-z.arg:ℂ)*I+(Real.pi:ℂ)*I by push_cast;ring,Complex.exp_add,←mul_assoc,phase_limit_pos,Complex.exp_pi_mul_I,mul_neg_one]

theorem sign_subseq (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    (∀ m:ℕ,∃ n≥m,0<detHilbert n α (Real.cosh (Real.pi*a))) ∧
    (∀ m:ℕ,∃ n≥m,detHilbert n α (Real.cosh (Real.pi*a))<0) := by
  let z:=complexAmplitude α a (Real.cosh (Real.pi*a))
  have hz:0<‖z‖:=amplitude_pos hα ha (Real.cosh_pos _)
  obtain ⟨C,hC,H⟩:=raw_main a α ha hα
  have Herr : ∀ᶠ n:ℕ in atTop,
    |(anchor α n)^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-
      (z*phase (Real.log (anchor α n)) a).re|≤C/(anchor α n)^2 := by
    filter_upwards [H] with n hn
    dsimp only at hn
    rw [amplitude_eq a α ha] at hn
    exact hn
  have Hzero:Tendsto (fun n:ℕ=>C/(anchor α n)^2) atTop (𝓝 0) := by
    have Hinv := tendsto_inv_atTop_zero.comp (anchor_tendsto α)
    simpa [div_eq_mul_inv,inv_pow] using ((Hinv.pow 2).const_mul C)
  let f:=fun n:ℕ=>(anchor α n)^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))
  let g:=fun n:ℕ=>(z*phase (Real.log (anchor α n)) a).re
  have Hdiff:Tendsto (fun n=>f n-g n) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero,Real.norm_eq_abs]
    exact squeeze_zero' (Eventually.of_forall (fun n=>abs_nonneg (f n-g n))) Herr Hzero
  have Hlim (k:ℕ→ℕ) (hk:Tendsto k atTop atTop) (w:ℂ)
      (hw:Tendsto (fun n=>phase (Real.log (anchor α (k n))) a) atTop (𝓝 w)) :
      Tendsto (f ∘ k) atTop (𝓝 (z*w).re) := by
    have H0:=Hdiff.comp hk
    have H1:=Complex.continuous_re.continuousAt.tendsto.comp (hw.const_mul z)
    have HH:=H0.add H1
    simpa [Function.comp_def,f,g] using HH
  obtain ⟨k,hk,Hk⟩:=anchor_phase_subsequence α a (-z.arg) hα ha
  obtain ⟨j,hj,Hj⟩:=anchor_phase_subsequence α a (Real.pi-z.arg) hα ha
  have Hpos:=Hlim k hk _ Hk
  have Hneg:=Hlim j hj _ Hj
  simp only [Complex.ofReal_neg] at Hpos
  rw [phase_limit_pos,Complex.ofReal_re] at Hpos
  rw [phase_limit_neg,Complex.neg_re,Complex.ofReal_re] at Hneg
  constructor
  · intro m
    have Hgood : ∀ᶠ n in atTop, 0<f (k n) := Hpos.eventually (lt_mem_nhds hz)
    have Hlarge:=hk.eventually_ge_atTop m
    have HN:=((anchor_tendsto α).comp hk).eventually_ge_atTop 1
    obtain ⟨n,hn,hm,hN⟩:=(Hgood.and (Hlarge.and HN)).exists
    refine ⟨k n,hm,?_⟩
    have hp:0<anchor α (k n):=by change 1≤anchor α (k n) at hN;linarith
    exact pos_of_mul_pos_right hn (Real.rpow_nonneg hp.le _)
  · intro m
    have Hgood : ∀ᶠ n in atTop, f (j n)<0 := Hneg.eventually (gt_mem_nhds (by linarith: -‖z‖<0))
    have Hlarge:=hj.eventually_ge_atTop m
    have HN:=((anchor_tendsto α).comp hj).eventually_ge_atTop 1
    obtain ⟨n,hn,hm,hN⟩:=(Hgood.and (Hlarge.and HN)).exists
    refine ⟨j n,hm,?_⟩
    have hp:0<anchor α (j n):=by change 1≤anchor α (j n) at hN;linarith
    exact neg_of_mul_neg_right hn (Real.rpow_nonneg hp.le _)

#print axioms anchor_phase_subsequence
#print axioms phase_limit_pos
#print axioms phase_limit_neg
#print axioms sign_subseq
end HilbertSignConsequences
