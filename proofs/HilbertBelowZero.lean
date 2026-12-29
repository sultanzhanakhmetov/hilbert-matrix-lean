import HilbertBelowTheorem6
open Filter Set
open scoped Topology
namespace HilbertBelowZero
open HilbertBelowTheorem6 HilbertBelowMain HilbertBelowCoefficient HilbertBelowCentered HilbertBelowSymbol HilbertBelowKernel
set_option maxHeartbeats 1000000

theorem Bimag_half (α:ℝ) (hα:1/2≤α):Bimag (1/2) α=1:=by
  have hG:0<Real.Gamma α:=Real.Gamma_pos_of_pos (by linarith)
  unfold Bimag
  rw [show 2*(1/2:ℝ)=1 by norm_num,show (1/2:ℝ)+1/2=1 by norm_num,show α-1/2+1/2=α by ring,Real.Gamma_one]
  field_simp [hG.ne']

theorem coefficient_half (α:ℝ) (hα:1/2≤α):Carticle (1/2) α=1:=by
  have H:=below_main_n (1/2) α (by norm_num) (by norm_num) hα
  simp only [show Real.pi*(1/2:ℝ)=Real.pi/2 by ring,Real.cos_pi_div_two,det_zero,
    show w0 (1/2)=0 by norm_num [w0],Real.rpow_zero,one_mul] at H
  have E:1/C (1/2) α=1:=tendsto_nhds_unique tendsto_const_nhds H
  have hp:0<C (1/2) α:=Real.exp_pos _
  rw [← C_eq_article (1/2) α (by norm_num) (by norm_num) hα]
  have HH:1=C (1/2) α:=by simpa using (div_eq_iff hp.ne').mp E
  exact HH.symm

#print axioms Bimag_half
#print axioms coefficient_half
end HilbertBelowZero
