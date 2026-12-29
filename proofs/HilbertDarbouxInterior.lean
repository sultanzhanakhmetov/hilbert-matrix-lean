import HilbertDarbouxUnknownLimit
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertDarbouxInterior
open HilbertDarbouxUnknownLimit HilbertDarbouxGeneratingLimit HilbertCenteredBinomial HilbertDarbouxMatching HilbertEulerConnection HilbertBetaMoments
set_option maxHeartbeats 1000000

noncomputable def amplitude (α a : ℝ) : ℂ :=
    Gamma (α:ℂ)*Gamma (2*(a:ℂ)*I)/(Gamma (s a)^2*Gamma (u α a))

theorem ampPlus_formula (α a : ℝ) (hα : 1/2<α) :
    ampPlus α a/Gamma (s a)=amplitude α a := by
  have hu : 0<(u α a).re := by rw [u_re];linarith
  have hv : 0<(v a).re := by rw [v,s_re];norm_num
  have hs : 0<(s a).re := by rw [s_re];norm_num
  have hα0 : 0<(α:ℂ).re := by simp;linarith
  have E : s a-v a=2*(a:ℂ)*I := by rw [show s a-v a=-(v a-s a) by ring,v_s];ring
  unfold ampPlus B amplitude
  rw [E,betaIntegral_eq_Gamma_mul_div _ _ hu hv,u_v]
  field_simp [Gamma_ne_zero_of_re_pos hu,Gamma_ne_zero_of_re_pos hv,Gamma_ne_zero_of_re_pos hs,Gamma_ne_zero_of_re_pos hα0]

theorem ampMinus_formula (α a : ℝ) (hα : 1/2<α) :
    ampMinus α a/Gamma (s (-a))=conj (amplitude α a) := by
  have hu : 0<(u α a).re := by rw [u_re];linarith
  have hv : 0<(v a).re := by rw [v,s_re];norm_num
  have hs : 0<(s a).re := by rw [s_re];norm_num
  have hα0 : 0<(α:ℂ).re := by simp;linarith
  have huc : 0<(conj (u α a)).re := by simpa using hu
  have E : u α a+v a-s a=conj (u α a) := by unfold u v s; simp [map_ofNat];ring
  have E' : conj (2*(a:ℂ)*I)=v a-s a := by rw [v_s];simp [map_ofNat]
  unfold ampMinus A amplitude
  rw [E,betaIntegral_eq_Gamma_mul_div _ _ hu hv,u_v]
  simp only [map_div₀,map_mul,map_pow,← Gamma_conj,conj_ofReal,E',s_conj]
  change Gamma (u α a)*Gamma (v a-s a)/Gamma (conj (u α a))/
    (Gamma (u α a)*Gamma (v a)/Gamma (α:ℂ))/Gamma (v a)=_
  have hv0 : Gamma (s (-a))≠0 := Gamma_ne_zero_of_re_pos (by rw [s_re];norm_num)
  unfold v
  field_simp [Gamma_ne_zero_of_re_pos hu,hv0,Gamma_ne_zero_of_re_pos huc,Gamma_ne_zero_of_re_pos hα0]

theorem centered_darboux_interior (α a : ℝ) (hα : 1/2<α) (ha : 0<a) :
    Tendsto (fun n : ℕ => w (α/2) n*(DualHahnCore.q α (a^2) n:ℂ)-
      (amplitude α a*z (α/2) a n+conj (amplitude α a)*conj (z (α/2) a n))) atTop (𝓝 0) := by
  have hα0 : 0<α := by linarith
  have H := identify_from_expansion α a hα0 ha _ _ (normalized_known_expansion α a hα ha)
  rw [ampPlus_formula α a hα,ampMinus_formula α a hα] at H
  exact centered_from_residual α a hα0 _ _ H

#print axioms ampPlus_formula
#print axioms ampMinus_formula
#print axioms centered_darboux_interior
end HilbertDarbouxInterior
