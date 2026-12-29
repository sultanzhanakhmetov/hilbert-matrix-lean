import HilbertPollaczekBoundary
import HilbertWaveMatch
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertDarbouxBoundary
open HilbertPollaczekBoundary HilbertDarbouxInterior HilbertDarbouxUnknownLimit HilbertCenteredBinomial HilbertDarbouxGeneratingLimit HilbertDarbouxMatching
set_option maxHeartbeats 1000000

theorem u_half (a : ℝ) : u (1/2) a=(a:ℂ)*I := by simp [u]

theorem amplitude_half (a : ℝ) (ha : 0<a) :
    boundaryPlus a/Gamma (s a)=amplitude (1/2) a := by
  have hG1 : Gamma ((a:ℂ)*I)≠0 := Gamma_ne_zero (fun m=>by
    intro E
    have H := congrArg Complex.im E
    simp at H
    linarith)
  have hG2 : Gamma (s a)≠0 := Gamma_ne_zero_of_re_pos (by rw [s_re];norm_num)
  have H := Gamma_mul_Gamma_add_half ((a:ℂ)*I)
  have HE : (a:ℂ)*I+1/2=s a := by unfold s;ring
  rw [HE] at H
  have E : s a-v a=2*(a:ℂ)*I := by rw [show s a-v a=-(v a-s a) by ring,v_s];ring
  have Htwo : (2:ℂ)^(1-2*(a:ℂ)*I)*(2:ℂ)^(2*(a:ℂ)*I)=2 := by
    rw [← cpow_add _ _ (by norm_num : (2:ℂ)≠0),sub_add_cancel,cpow_one]
  rw [show 2*((a:ℂ)*I)=2*(a:ℂ)*I by ring] at H
  have H'' : Gamma ((a:ℂ)*I)*Gamma (s a)*(2:ℂ)^(2*(a:ℂ)*I)=
    2*Gamma (2*(a:ℂ)*I)*(Real.sqrt Real.pi:ℂ) := by
    rw [H]
    calc
      _ = Gamma (2*(a:ℂ)*I)*(Real.sqrt Real.pi:ℂ)*
        ((2:ℂ)^(1-2*(a:ℂ)*I)*(2:ℂ)^(2*(a:ℂ)*I)) := by ac_rfl
      _ = _ := by rw [Htwo];ring
  unfold boundaryPlus amplitude
  rw [E,u_half]
  have HG : Gamma ((1/2:ℝ):ℂ)=(Real.sqrt Real.pi:ℂ) := by
    rw [show ((1/2:ℝ):ℂ)=(1/2:ℂ) by push_cast;ring,Gamma_one_half_eq,Real.sqrt_eq_rpow]
    rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by push_cast;ring,← ofReal_cpow Real.pi_pos.le]
  rw [HG]
  field_simp [hG1,hG2]
  linear_combination H''

theorem amplitude_half_conj (a : ℝ) (ha : 0<a) :
    boundaryMinus a/Gamma (s (-a))=conj (amplitude (1/2) a) := by
  rw [← amplitude_half a ha]
  unfold boundaryPlus boundaryMinus
  simp only [map_div₀,map_mul,← Gamma_conj,s_conj]
  have E : conj ((2:ℂ)^(s a-v a))=(2:ℂ)^(v a-s a) := by
    have harg : (2:ℂ).arg≠Real.pi := by
      rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,arg_ofReal_of_nonneg (by norm_num)]
      exact Real.pi_ne_zero.symm
    have H := cpow_conj (2:ℂ) (s a-v a) harg
    rw [show conj (2:ℂ)=2 by simp [map_ofNat],map_sub,s_conj] at H
    unfold v at H ⊢
    rw [s_conj,neg_neg] at H
    exact H.symm
  rw [E]
  congr 2
  simp [map_ofNat]

theorem centered_darboux_half (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ => w ((1/2:ℝ)/2) n*(DualHahnCore.q (1/2) (a^2) n:ℂ)-
      (amplitude (1/2) a*z ((1/2:ℝ)/2) a n+conj (amplitude (1/2) a)*conj (z ((1/2:ℝ)/2) a n))) atTop (𝓝 0) := by
  have H := identify_from_expansion (1/2) a (by norm_num) ha _ _ (boundary_expansion a)
  rw [amplitude_half a ha,amplitude_half_conj a ha] at H
  exact centered_from_residual (1/2) a (by norm_num) _ _ H

theorem centered_darboux (α a : ℝ) (hα : 1/2≤α) (ha : 0<a) :
    Tendsto (fun n : ℕ => w (α/2) n*(DualHahnCore.q α (a^2) n:ℂ)-
      (amplitude α a*z (α/2) a n+conj (amplitude α a)*conj (z (α/2) a n))) atTop (𝓝 0) := by
  rcases hα.eq_or_lt with h|h
  · subst α
    exact centered_darboux_half a ha
  · exact centered_darboux_interior α a h ha

#print axioms amplitude_half
#print axioms amplitude_half_conj
#print axioms centered_darboux_half
#print axioms centered_darboux
end HilbertDarbouxBoundary
