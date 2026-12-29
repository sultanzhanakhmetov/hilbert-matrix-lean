import HilbertContinuationAbove
import HilbertContinuationBelow
import HilbertContinuationPole
open Complex Set Filter
open scoped Topology
namespace HilbertContinuationFinal
open HilbertContinuationCoefficient HilbertContinuationPole
set_option maxHeartbeats 1500000

-- The continuation coordinate is w=i*a, so a=-i*d corresponds to w=d.
noncomputable def Domain : Set ℂ := (fun a:ℂ=>a*Complex.I) ⁻¹' Dom
noncomputable def coefficient (α:ℝ) (a:ℂ):ℂ:=Cext α (a*Complex.I)

theorem domain_open:IsOpen Domain:=Dom_open.preimage (by fun_prop)
theorem domain_segment (d:ℝ) (hd:0≤d) (hd1:d<1):(-(d:ℂ)*Complex.I)∈Domain:=by
  change -(d:ℂ)*Complex.I*Complex.I∈Dom
  rw [show -(d:ℂ)*Complex.I*Complex.I=(d:ℂ) by rw [mul_assoc,← pow_two,Complex.I_sq];ring]
  exact segment_in_Dom d hd hd1

theorem domain_above (a:ℝ) (ha:0<a) (ha1:a<1):(a:ℂ)∈Domain:=by
  change (a:ℂ)*Complex.I∈Dom
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
    exact ha1
  · rw [HilbertContinuationAbove.H0_above a ha,Complex.ofReal_re]
    exact HilbertContinuationAbove.hzero_pos a ha
  · norm_num [Complex.mul_re]

theorem meromorphic (α:ℝ) (hα:1/2≤α):MeromorphicOn (coefficient α) Domain:=by
  have H : AnalyticOnNhd ℂ (fun a:ℂ=>Creg α (a*Complex.I)) Domain:=by
    intro a ha
    exact (Creg_analytic α hα (a*Complex.I) ha).comp (f:=fun z:ℂ=>z*Complex.I) (by fun_prop)
  have HI:AnalyticOnNhd ℂ (fun a:ℂ=>a*Complex.I) Domain:=fun a ha=>by fun_prop
  exact H.meromorphicOn.fun_div HI.meromorphicOn

theorem above (a α:ℝ) (ha:0<a) (hα:1/2≤α):
    coefficient α (a:ℂ)=HilbertStatement.complexAmplitude α a (Real.cosh (Real.pi*a))/2:=
  HilbertContinuationAbove.Cext_above a α ha hα

theorem below (d α:ℝ) (hd:0<d) (hd1:d<1) (hα:1/2≤α):
    coefficient α (-(d:ℂ)*Complex.I)=(HilbertBelowTheorem6.Carticle d α:ℂ):=by
  unfold coefficient
  rw [show -(d:ℂ)*Complex.I*Complex.I=(d:ℂ) by rw [mul_assoc,← pow_two,Complex.I_sq];ring]
  exact HilbertContinuationBelow.Cext_below d α hd hd1 hα

theorem regular_off_zero (α:ℝ) (hα:1/2≤α) (a:ℂ) (ha:a∈Domain) (hn:a≠0):
    AnalyticAt ℂ (coefficient α) a:=by
  have H:=Cext_analytic_off_zero α hα (a*Complex.I) ha (mul_ne_zero hn Complex.I_ne_zero)
  exact H.comp (f:=fun z:ℂ=>z*Complex.I) (by fun_prop)

theorem removable_at_half:
    ∃ f:ℂ→ℂ,AnalyticAt ℂ f 0 ∧ ∀ a≠0,f a=coefficient (1/2) a:=by
  obtain ⟨f,hf,hE⟩:=removable_half
  refine ⟨fun a=>f (a*Complex.I),?_,fun a ha=>hE (a*Complex.I) (mul_ne_zero ha Complex.I_ne_zero)⟩
  have H:AnalyticAt ℂ f ((0:ℂ)*Complex.I):=by simpa using hf
  exact H.comp (f:=fun z:ℂ=>z*Complex.I) (by fun_prop)

theorem pole_positive (α:ℝ) (hα:1/2<α):
    Tendsto (fun a:ℂ=>a*coefficient α a) (𝓝[≠] 0) (𝓝 (Creg α 0/Complex.I)) ∧ Creg α 0/Complex.I≠0:=by
  refine ⟨?_,div_ne_zero (Creg_zero_b_pos α hα) Complex.I_ne_zero⟩
  have H:ContinuousAt (fun a:ℂ=>Creg α (a*Complex.I)/Complex.I) 0:=by
    apply ContinuousAt.div_const
    have Hc:ContinuousAt (Creg α) ((0:ℂ)*Complex.I):=by simpa using (Creg_analytic α hα.le 0 zero_in_Dom).continuousAt
    exact Hc.comp (f:=fun a:ℂ=>a*Complex.I) (by fun_prop) 
  have H':Tendsto (fun a:ℂ=>Creg α (a*Complex.I)/Complex.I) (𝓝[≠] 0) (𝓝 (Creg α 0/Complex.I)):=by
    simpa using H.tendsto.mono_left nhdsWithin_le_nhds
  apply H'.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have hn:a≠0:=ha
  unfold coefficient Cext
  field_simp [hn,Complex.I_ne_zero]

#print axioms domain_open
#print axioms domain_segment
#print axioms domain_above
#print axioms meromorphic
#print axioms above
#print axioms below
#print axioms regular_off_zero
#print axioms removable_at_half
#print axioms pole_positive
end HilbertContinuationFinal
