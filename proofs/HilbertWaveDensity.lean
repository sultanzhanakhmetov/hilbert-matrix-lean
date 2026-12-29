import HilbertDarbouxInterior
import DualHahnGamma
import HilbertReflectedGammaBound
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertWaveDensity
open DualHahnGamma HilbertReflectedGammaBound HilbertGammaRatioPolynomial
set_option maxHeartbeats 1000000

noncomputable def B (α x : ℝ) : ℂ :=
  Gamma (α:ℂ)*Gamma ((2*x:ℝ)*I)/(Gamma ((1/2:ℂ)+(x:ℂ)*I)^2*Gamma (((α-1/2:ℝ):ℂ)+(x:ℂ)*I))

theorem gamma_shift_ne (c x : ℝ) (hx : x≠0) : Gamma ((c:ℂ)+(x:ℂ)*I)≠0 :=
  Gamma_ne_zero_im _ (by simpa using hx)

theorem B_ne_zero (α x : ℝ) (hα : 0<α) (hx : x≠0) : B α x≠0 := by
  unfold B
  apply div_ne_zero
  · exact mul_ne_zero (Gamma_ne_zero_of_re_pos (by simpa using hα))
      (by convert gamma_shift_ne 0 (2*x) (by positivity) using 1 <;> simp)
  · exact mul_ne_zero (pow_ne_zero _ (by simpa using gamma_shift_ne (1/2) x hx)) (gamma_shift_ne (α-1/2) x hx)

theorem B_conj (α x : ℝ) : B α (-x)=conj (B α x) := by
  unfold B
  simp only [map_div₀,map_mul,map_pow,← Gamma_conj,conj_ofReal,conj_I,map_add,map_sub,map_ofNat,map_one]
  push_cast
  congr 2 <;> try congr 1 <;> ring

theorem density_B (α x : ℝ) (hα : 0<α) (hx : x≠0) :
    density α x=(2*Real.pi*‖B α x‖^2)⁻¹ := by
  unfold density weight B
  have Hα : Real.Gamma α≠0 := ne_of_gt (Real.Gamma_pos_of_pos hα)
  have H1 : ‖Gamma ((1/2:ℂ)+(x:ℂ)*I)‖≠0 := norm_ne_zero_iff.mpr (by simpa using gamma_shift_ne (1/2) x hx)
  have H2 : ‖Gamma (((α-1/2:ℝ):ℂ)+(x:ℂ)*I)‖≠0 := norm_ne_zero_iff.mpr (gamma_shift_ne _ _ hx)
  have H3 : ‖Gamma ((2*x:ℝ)*I)‖≠0 := norm_ne_zero_iff.mpr (by convert gamma_shift_ne 0 (2*x) (by positivity) using 1 <;> simp)
  rw [norm_div,norm_mul,norm_mul,norm_pow,Complex.Gamma_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.Gamma_pos_of_pos hα)]
  push_cast at *
  field_simp [Hα,H1,H2,H3,Real.pi_ne_zero,abs_ne_zero.mpr Hα] <;> ring

theorem B_quotient (α x : ℝ) (hα : 0<α) (hx : x≠0) :
    B α x/B α (-x)=quotient (α-1/2) (x:ℂ) := by
  unfold B quotient term
  have HA : Gamma (α:ℂ)≠0 := Gamma_ne_zero_of_re_pos (by simpa using hα)
  have HG (c t : ℝ) (ht : t≠0) : Gamma ((c:ℂ)+(t:ℂ)*I)≠0 := gamma_shift_ne c t ht
  have H2x : 2*x≠0 := by positivity
  have H2nx : 2*(-x)≠0 := mul_ne_zero (by norm_num) (neg_ne_zero.mpr hx)
  have H : ∀ c:ℝ,Gamma ((c:ℂ)-(x:ℂ)*I)≠0 := by
    intro c
    convert HG c (-x) (neg_ne_zero.mpr hx) using 1
    push_cast;ring
  have Hplus : Gamma ((2*x:ℝ)*I)≠0 := by convert HG 0 (2*x) H2x using 1 <;> simp
  have Hminus : Gamma ((2*(-x):ℝ)*I)≠0 := by convert HG 0 (2*(-x)) H2nx using 1 <;> simp
  push_cast at *
  have E1 : 2*I*(x:ℂ)=2*(x:ℂ)*I := by ring
  have E2 : -1*I*(x:ℂ)=-(x:ℂ)*I := by ring
  simp only [ofReal_zero,zero_add,zero_sub,ofReal_one,ofReal_neg,ofReal_ofNat,neg_mul,one_mul] at *
  try rw [E1]
  try rw [E2]
  field_simp [HA,Hplus,Hminus,H,HG _ _ hx,HG _ _ (neg_ne_zero.mpr hx)] <;> ring

theorem B_amplitude (α x : ℝ) : B α x=HilbertDarbouxInterior.amplitude α x := by
  unfold B HilbertDarbouxInterior.amplitude HilbertCenteredBinomial.s HilbertDarbouxGeneratingLimit.u
  push_cast
  rfl

#print axioms B_amplitude
#print axioms B_ne_zero
#print axioms B_conj
#print axioms density_B
#print axioms B_quotient
end HilbertWaveDensity
