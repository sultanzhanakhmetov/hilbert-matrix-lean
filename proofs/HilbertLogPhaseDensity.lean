import HilbertWaveFrequency
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Topology ComplexConjugate
namespace HilbertLogPhaseDensity
open HilbertWaveFrequency
set_option maxHeartbeats 1000000

theorem log_phase_subsequence (b a θ : ℝ) (hb : 0<b) (ha : 0<a) :
    ∃ k : ℕ→ℕ, Tendsto k atTop atTop ∧
      Tendsto (fun n => phase (Real.log (b+k n)) a) atTop (𝓝 (Complex.exp ((θ:ℂ)*Complex.I))) := by
  let t := fun n : ℕ => (2*Real.pi*n+θ)/a
  let e := fun n => Real.exp (t n)
  let k := fun n => ⌊e n⌋₊
  have ht : Tendsto t atTop atTop := by
    have H : Tendsto (fun n : ℕ => (n:ℝ)*(2*Real.pi/a)) atTop atTop :=
      Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop
    convert tendsto_atTop_add_const_right atTop (θ/a) H using 1
    funext n
    unfold t
    ring
  have he : Tendsto e atTop atTop := Real.tendsto_exp_atTop.comp ht
  have hep (n : ℕ) : 0<e n := Real.exp_pos _
  have hk : Tendsto k atTop atTop := by
    apply tendsto_atTop.2
    intro N
    filter_upwards [he.eventually_ge_atTop ((N:ℝ)+1)] with n hn
    have H := Nat.lt_floor_add_one (e n)
    have HN : (N:ℝ)≤k n := by dsimp [k]; linarith
    exact_mod_cast HN
  let ratio := fun n : ℕ => (b+k n)/e n
  have hr (n : ℕ) : 0<ratio n := by dsimp [ratio]; positivity
  have Herr (n : ℕ) : |ratio n-1|≤(b+1)/e n := by
    have H1 := Nat.floor_le (hep n).le
    have H2 := Nat.lt_floor_add_one (e n)
    have H : |b+(k n:ℝ)-e n|≤b+1 := by
      rw [abs_le]
      dsimp [k]
      constructor <;> linarith
    rw [show ratio n-1=(b+(k n:ℝ)-e n)/e n by unfold ratio; field_simp [(hep n).ne'],abs_div,abs_of_pos (hep n)]
    exact div_le_div_of_nonneg_right H (hep n).le
  have Hdiv : Tendsto (fun n => (b+1)/e n) atTop (𝓝 0) := by
    simp_rw [div_eq_mul_inv]
    simpa using (tendsto_inv_atTop_zero.comp he).const_mul (b+1)
  have Hnorm := squeeze_zero (fun n => abs_nonneg (ratio n-1)) Herr Hdiv
  have Hratio : Tendsto ratio atTop (𝓝 1) := tendsto_iff_dist_tendsto_zero.mpr (by simpa [Real.dist_eq] using Hnorm)
  have Hlog : Tendsto (fun n => Real.log (ratio n)) atTop (𝓝 0) := by
    simpa using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp Hratio
  have E (n : ℕ) : a*Real.log (b+k n)=2*Real.pi*n+θ+a*Real.log (ratio n) := by
    have H : b+(k n:ℝ)=e n*ratio n := by unfold ratio; field_simp [(hep n).ne']
    rw [H,Real.log_mul (hep n).ne' (hr n).ne']
    have H' : Real.log (e n)=t n := Real.log_exp _
    rw [H']
    unfold t
    field_simp
  have Hphase (n : ℕ) : phase (Real.log (b+k n)) a=
      Complex.exp ((θ:ℂ)*Complex.I)*Complex.exp (((a*Real.log (ratio n):ℝ):ℂ)*Complex.I) := by
    unfold phase
    rw [← Complex.ofReal_mul,E]
    push_cast
    rw [show ((2:ℂ)*Real.pi*(n:ℂ)+(θ:ℂ)+(a:ℂ)*↑(Real.log (ratio n)))*Complex.I=
      (n:ℂ)*(2*Real.pi*Complex.I)+(θ:ℂ)*Complex.I+((a:ℂ)*↑(Real.log (ratio n)))*Complex.I by ring,
      Complex.exp_add,Complex.exp_add,Complex.exp_nat_mul,Complex.exp_two_pi_mul_I,one_pow,one_mul]
  refine ⟨k,hk,?_⟩
  simp_rw [Hphase]
  have Hc : Tendsto (fun n => (((a*Real.log (ratio n):ℝ):ℂ)*Complex.I)) atTop (𝓝 0) := by
    have H := Complex.continuous_ofReal.continuousAt.tendsto.comp (Hlog.const_mul a)
    simpa using H.mul_const Complex.I
  have H := Complex.continuous_exp.continuousAt.tendsto.comp Hc
  simpa using H.const_mul (Complex.exp ((θ:ℂ)*Complex.I))

theorem phase_coeff_unique (b a : ℝ) (hb : 0<b) (ha : 0<a) (c d : ℂ)
    (h : Tendsto (fun k : ℕ => c*phase (Real.log (b+k)) a+d*conj (phase (Real.log (b+k)) a)) atTop (𝓝 0)) :
    c=0 ∧ d=0 := by
  obtain ⟨k,hk,hk0⟩ := log_phase_subsequence b a 0 hb ha
  have H₀ := h.comp hk
  have H₁ := (hk0.const_mul c).add ((Complex.continuous_conj.continuousAt.tendsto.comp hk0).const_mul d)
  have Hsum : c+d=0 := by
    have H : Tendsto (fun n => c*phase (Real.log (b+k n)) a+d*conj (phase (Real.log (b+k n)) a)) atTop (𝓝 (c+d)) := by simpa using H₁
    exact tendsto_nhds_unique H H₀
  obtain ⟨j,hj,hj0⟩ := log_phase_subsequence b a (Real.pi/2) hb ha
  have E : Complex.exp (((Real.pi/2:ℝ):ℂ)*Complex.I)=Complex.I := by
    push_cast
    exact Complex.exp_pi_div_two_mul_I
  rw [E] at hj0
  have H₂ := h.comp hj
  have H₃ := (hj0.const_mul c).add ((Complex.continuous_conj.continuousAt.tendsto.comp hj0).const_mul d)
  have Hdiff : c*Complex.I+d*(-Complex.I)=0 := by
    have H : Tendsto (fun n => c*phase (Real.log (b+j n)) a+d*conj (phase (Real.log (b+j n)) a)) atTop (𝓝 (c*Complex.I+d*(-Complex.I))) := by simpa using H₃
    exact tendsto_nhds_unique H H₂
  have Hcd : c-d=0 := by
    apply (mul_eq_zero.mp (show (c-d)*Complex.I=0 by linear_combination Hdiff)).resolve_right Complex.I_ne_zero
  constructor
  · linear_combination (1/2:ℂ)*Hsum + (1/2:ℂ)*Hcd
  · linear_combination (1/2:ℂ)*Hsum - (1/2:ℂ)*Hcd

#print axioms log_phase_subsequence
#print axioms phase_coeff_unique
end HilbertLogPhaseDensity
