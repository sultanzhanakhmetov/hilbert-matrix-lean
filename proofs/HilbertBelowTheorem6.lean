import HilbertBelowCoefficient
open Set Filter MeasureTheory
open scoped Topology
namespace HilbertBelowTheorem6
open HilbertBelowCoefficient HilbertBelowCentered HilbertBelowMain HilbertBelowKernel HilbertBelowConstantSplit HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1500000

noncomputable def Bimag (d α:ℝ):ℝ:=
  Real.Gamma α*Real.Gamma (2*d)/(Real.Gamma (1/2+d)^2*Real.Gamma (α-1/2+d))

-- This is the coefficient in §6 after canceling C/(c-ia)=c+ia.
noncomputable def Carticle (d α:ℝ):ℝ:=
  (1/2+d)*Real.exp (LstarD d+JD d (α-1/2))*Bimag d α*Hminus d (1/2)/Hminus d d

theorem Bimag_eq (d α:ℝ) (hd:0<d) (hα:1/2≤α):
    Bimag d α=4^(d-1/2)/Real.Gamma (1/2+d)*
      (Real.Gamma α*Real.Gamma d/(Real.Gamma (1/2)*Real.Gamma (α-1/2+d))) := by
  have H:=Real.Gamma_mul_Gamma_add_half d
  have Hpow:(4:ℝ)^(d-1/2)=(2:ℝ)^(2*d-1):=by
    rw [show (4:ℝ)=2^2 by norm_num,← Real.rpow_natCast_mul (by norm_num:0≤(2:ℝ)) 2 (d-1/2)]
    congr 1;ring
  have Hpow2:(2:ℝ)^(1-2*d)=((2:ℝ)^(2*d-1))⁻¹:=by
    rw [← Real.rpow_neg (by norm_num : 0≤(2:ℝ))]
    congr 1;ring
  rw [show d+1/2=1/2+d by ring,Hpow2,← Real.Gamma_one_half_eq] at H
  unfold Bimag
  rw [Hpow]
  have hG1:0<Real.Gamma (1/2+d):=Real.Gamma_pos_of_pos (by positivity)
  have hG2:0<Real.Gamma (α-1/2+d):=Real.Gamma_pos_of_pos (by linarith)
  have hG3:0<Real.Gamma (1/2):=Real.Gamma_pos_of_pos (by norm_num)
  have hP:0<(2:ℝ)^(2*d-1):=Real.rpow_pos_of_pos (by norm_num) _
  have HG:Real.Gamma (2*d)=Real.Gamma d*Real.Gamma (1/2+d)*(2:ℝ)^(2*d-1)/Real.Gamma (1/2):=by
    apply (eq_div_iff hG3.ne').mpr
    field_simp [hP.ne'] at H
    rw [show (1+2*d)/2=1/2+d by ring] at H
    exact H.symm
  rw [HG]
  field_simp [hG1.ne',hG2.ne',hG3.ne']
  <;> ring

theorem C_eq_article (d α:ℝ) (hd:0<d) (hd1:d<1) (hα:1/2≤α):C d α=Carticle d α:=by
  rw [C_eq_explicit d α hd hd1 hα]
  unfold Cexplicit Carticle
  rw [Bimag_eq d α hd hα]
  ring

theorem below_threshold (β α:ℝ) (hb0:-1<β) (hb1:β<1) (hα:1/2≤α):
    let d:=Real.arccos β/Real.pi
    Tendsto (fun n:ℕ=>detHilbert n α β/((anchor α n)^(-Real.arcsin β/(2*Real.pi)-(Real.arcsin β)^2/(2*Real.pi^2))*Carticle d α)) atTop (𝓝 1):=by
  let d:=Real.arccos β/Real.pi
  have hd:0<d:=div_pos (Real.arccos_pos.mpr hb1) Real.pi_pos
  have hd1:d<1:=by
    unfold d
    apply (div_lt_one Real.pi_pos).mpr
    have H:=Real.arccos_le_pi β
    by_contra! hc
    have HE:Real.arccos β=Real.pi:=le_antisymm H hc
    have HE2:=Real.cos_arccos hb0.le hb1.le
    rw [HE,Real.cos_pi] at HE2
    linarith
  have H:=below_main_beta β α hb0 hb1 hα
  dsimp only at H
  rw [w_exponent β,C_eq_article _ α hd hd1 hα] at H
  exact H

#print axioms Bimag_eq
#print axioms C_eq_article
#print axioms below_threshold
end HilbertBelowTheorem6
