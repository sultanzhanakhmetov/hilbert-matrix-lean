import HilbertBetaModelExact
import HilbertLogPhaseDensity
open Filter Set Complex
open scoped Topology
namespace HilbertAbelPhaseUniqueness
open HilbertBetaModelExact
set_option maxHeartbeats 1000000

noncomputable def p (a ε : ℝ) : ℂ := (ε:ℂ)^((a:ℂ)*I)

theorem p_norm (a ε : ℝ) (he : 0<ε) : ‖p a ε‖=1 := by
  rw [p,norm_cpow_eq_rpow_re_of_pos he]
  simp

theorem p_mul_neg (a ε : ℝ) (he : 0<ε) : p a ε*p (-a) ε=1 := by
  unfold p
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr he.ne')]
  rw [show (a:ℂ)*I+((-a:ℝ):ℂ)*I=0 by push_cast;ring,cpow_zero]

theorem exact_phase_sequence (a θ : ℝ) (ha : 0<a) :
    ∃ e : ℕ→ℝ, Tendsto e atTop (𝓝[>] 0) ∧
      (∀ n,p a (e n)=Complex.exp ((θ:ℂ)*I)) ∧
      (∀ n,p (-a) (e n)=Complex.exp (-(θ:ℂ)*I)) := by
  let t := fun n : ℕ => (2*Real.pi*n-θ)/a
  let e := fun n : ℕ => Real.exp (-(t n))
  have ht : Tendsto t atTop atTop := by
    have H : Tendsto (fun n : ℕ => (n:ℝ)*(2*Real.pi/a)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
    convert tendsto_atTop_add_const_right atTop (-(θ/a)) H using 1
    funext n
    unfold t
    ring
  have he : Tendsto e atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ht),?_⟩
    exact Eventually.of_forall (fun n=>Real.exp_pos _)
  have E (n : ℕ) : (a:ℂ)*(Real.log (e n):ℂ)=θ-2*Real.pi*n := by
    dsimp [e,t]
    rw [Real.log_exp]
    push_cast
    field_simp [show (a:ℂ)≠0 from ofReal_ne_zero.mpr ha.ne']
    <;> ring
  refine ⟨e,he,?_,?_⟩
  · intro n
    rw [p,cpow_pos_exp _ (Real.exp_pos _)]
    rw [show (Real.log (e n):ℂ)*((a:ℂ)*I)=((θ:ℂ)-2*Real.pi*n)*I by rw [← E n];ring]
    rw [show ((θ:ℂ)-2*Real.pi*n)*I=(θ:ℂ)*I- (n:ℂ)*(2*Real.pi*I) by ring,exp_sub,exp_nat_mul,exp_two_pi_mul_I,one_pow,div_one]
  · intro n
    rw [p,cpow_pos_exp _ (Real.exp_pos _)]
    rw [show (Real.log (e n):ℂ)*(((-a:ℝ):ℂ)*I)=-(θ:ℂ)*I+(n:ℂ)*(2*Real.pi*I) by push_cast;linear_combination -I*(E n)]
    rw [exp_add,exp_nat_mul,exp_two_pi_mul_I,one_pow,mul_one]

theorem phase_unique (a : ℝ) (ha : 0<a) (C D : ℂ)
    (H : Tendsto (fun ε : ℝ => C*p a ε+D*p (-a) ε) (𝓝[>] 0) (𝓝 0)) :
    C=0 ∧ D=0 := by
  obtain ⟨e,he,hp,hm⟩ := exact_phase_sequence a 0 ha
  have H0 := H.comp he
  simp only [Function.comp_def,hp,hm,ofReal_zero,zero_mul,neg_zero,exp_zero,mul_one] at H0
  have E0 : C+D=0 := tendsto_nhds_unique tendsto_const_nhds H0
  obtain ⟨f,hf,hp',hm'⟩ := exact_phase_sequence a (Real.pi/2) ha
  have H1 := H.comp hf
  simp only [Function.comp_def,hp',hm'] at H1
  have E : exp (((Real.pi/2:ℝ):ℂ)*I)=I := by push_cast; exact exp_pi_div_two_mul_I
  have E' : exp (-((Real.pi/2:ℝ):ℂ)*I)= -I := by
    rw [neg_mul,exp_neg,E]
    exact inv_I
  rw [E,E'] at H1
  have E1 : C*I+D*(-I)=0 := tendsto_nhds_unique tendsto_const_nhds H1
  have E2 : C-D=0 := (mul_eq_zero.mp (show (C-D)*I=0 by linear_combination E1)).resolve_right I_ne_zero
  exact ⟨by linear_combination (1/2:ℂ)*E0+(1/2:ℂ)*E2,
    by linear_combination (1/2:ℂ)*E0-(1/2:ℂ)*E2⟩

#print axioms exact_phase_sequence
#print axioms phase_unique
end HilbertAbelPhaseUniqueness
