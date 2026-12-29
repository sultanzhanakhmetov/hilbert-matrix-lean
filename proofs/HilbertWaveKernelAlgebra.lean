import HilbertWaveDensity
import HilbertWaveLemma
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertWaveKernelAlgebra
open HilbertWaveDensity HilbertWaveFrequency
set_option maxHeartbeats 1000000

theorem phase_conj (L x : ℝ) : conj (phase L x)=phase (-L) x := by
  unfold phase
  rw [← Complex.exp_conj]
  simp <;> ring

theorem phase_mul (L M x : ℝ) : phase L x*phase M x=phase (L+M) x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem basic_expand (b p q : ℂ) (hb : b≠0) :
    ((b*p+conj (b*p))*(b*q+conj (b*q)))/(b*conj b)=
        p*conj q+conj p*q+(b/conj b)*(p*q)+conj ((b/conj b)*(p*q)) := by
  have H : conj b≠0 := by simpa using hb
  simp only [map_mul,map_div₀,starRingEnd_self_apply]
  field_simp [hb,H]
  ring

theorem weighted_expand (α x L M : ℝ) (u v : ℂ) (hα : 0<α) (hx : x≠0) :
    ((B α x*(phase L x*(1+u))+conj (B α x*(phase L x*(1+u))))*
      (B α x*(phase M x*(1+v))+conj (B α x*(phase M x*(1+v))))*
      ((DualHahnGamma.density α x:ℝ):ℂ)) =
    (phase (L-M) x*((1+u)*(1+conj v)) + conj (phase (L-M) x*((1+u)*(1+conj v))) +
      phase (L+M) x*HilbertReflectedGammaBound.quotient (α-1/2) (x:ℂ)*((1+u)*(1+v)) +
      conj (phase (L+M) x*HilbertReflectedGammaBound.quotient (α-1/2) (x:ℂ)*((1+u)*(1+v)))) /
      (2*(Real.pi:ℂ)) := by
  have HB := B_ne_zero α x hα hx
  rw [density_B α x hα hx]
  push_cast
  have Hnorm : B α x*conj (B α x)=((‖B α x‖^2:ℝ):ℂ) := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
  push_cast at Hnorm
  rw [← Hnorm]
  rw [show ∀ p q b : ℂ, p*q*(2*(Real.pi:ℂ)*(b*conj b))⁻¹=
      (p*q/(b*conj b))/(2*(Real.pi:ℂ)) by intro p q b; simp only [div_eq_mul_inv,mul_inv_rev];ring]
  rw [basic_expand _ _ _ HB]
  rw [← B_conj, B_quotient α x hα hx]
  simp only [map_mul,map_add,map_one,phase_conj,starRingEnd_self_apply]
  have H1 := phase_mul L (-M) x
  have H2 := phase_mul (-L) M x
  have H3 := phase_mul L M x
  have H4 := phase_mul (-L) (-M) x
  rw [show L+ -M=L-M by ring] at H1
  rw [show -L+M= -(L-M) by ring] at H2
  rw [show -L+ -M= -(L+M) by ring] at H4
  -- normalize products without unfolding exponential
  congr 1
  calc
    _ = (phase L x*phase (-M) x)*((1+u)*(1+conj v))+
      (phase (-L) x*phase M x)*((1+conj u)*(1+v))+
      HilbertReflectedGammaBound.quotient (α-1/2) (x:ℂ)*(phase L x*phase M x)*((1+u)*(1+v))+
      conj (HilbertReflectedGammaBound.quotient (α-1/2) (x:ℂ))*(phase (-L) x*phase (-M) x)*((1+conj u)*(1+conj v)) := by ring
    _ = _ := by rw [H1,H2,H3,H4];ring

#print axioms phase_conj
#print axioms basic_expand
#print axioms weighted_expand
end HilbertWaveKernelAlgebra
