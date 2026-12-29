import HilbertFixedWave
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertLocalWaveBound
open HilbertWaveDensity HilbertWaveFrequency HilbertWaveLemma HilbertWaveEntryPointwise
set_option maxHeartbeats 1500000

theorem gamma_line_continuous (c b:ℝ) (hb:b≠0) :
    ContinuousOn (fun x:ℝ=>Gamma ((c:ℂ)+(b*x:ℝ)*I)) (Ioi 0) := by
  intro x hx
  have Hne (n:ℕ):((c:ℂ)+(b*x:ℝ)*I)≠-(n:ℂ) := by
    intro H
    have E:=congrArg Complex.im H
    simp [Complex.add_im,Complex.mul_im] at E
    exact E.elim hb (ne_of_gt hx)
  have Hc : ContinuousAt (fun z:ℂ=>Gamma z) ((c:ℂ)+(b*x:ℝ)*I):=(Complex.differentiableAt_Gamma _ Hne).continuousAt
  exact (Hc.comp (f:=fun x:ℝ=>((c:ℂ)+(b*x:ℝ)*I)) (by fun_prop)).continuousWithinAt

theorem B_cont (α:ℝ) : ContinuousOn (B α) (Ioi 0) := by
  unfold B
  have H0:=gamma_line_continuous 0 2 (by norm_num)
  have H1:=gamma_line_continuous (1/2) 1 (by norm_num)
  have H2:=gamma_line_continuous (α-1/2) 1 (by norm_num)
  have HE : ContinuousOn (fun x:ℝ=>Gamma ((2*x:ℝ)*I)) (Ioi 0):=by simpa using H0
  have HE1 : ContinuousOn (fun x:ℝ=>Gamma ((1/2:ℂ)+(x:ℂ)*I)) (Ioi 0):=by simpa using H1
  have HE2 : ContinuousOn (fun x:ℝ=>Gamma (((α-1/2:ℝ):ℂ)+(x:ℂ)*I)) (Ioi 0):=by simpa using H2
  apply (continuousOn_const.mul HE).div ((HE1.pow 2).mul HE2)
  intro x hx
  exact mul_ne_zero (pow_ne_zero _ (by simpa using gamma_shift_ne (1/2) x (ne_of_gt hx))) (gamma_shift_ne _ _ (ne_of_gt hx))

theorem local_wave_bound (α l r:ℝ) (hα:1/2≤α) (hl:0<l) (hlr:l≤r) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,∀ x∈Icc l r,|DualHahnCore.q α (x^2) j|≤C*Real.sqrt (1/X α j) := by
  obtain ⟨D,hD,HD⟩:=wave_lemma α hα
  have Hcont : ContinuousOn (fun x:ℝ=>‖B α x‖) (Icc l r) :=
    (B_cont α).norm.mono (fun x hx=>hl.trans_le hx.1)
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlr) Hcont
  let M:=‖B α x‖
  have HM : ∀ z∈Icc l r,‖B α z‖≤M:=fun z hz=>hmax hz
  have HX : Tendsto (X α) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  have Hwin : ∀ᶠ j:ℕ in atTop,r≤2*(X α j)^(1/8:ℝ) := by
    have H:=(tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp HX
    filter_upwards [H.eventually_ge_atTop r] with j hj
    change r≤(X α j)^(1/8:ℝ) at hj
    linarith
  let C:=1+2*M*(1+D*(1+r)^5)
  have hM:0≤M:=norm_nonneg _
  have hr:0<r:=hl.trans_le hlr
  refine ⟨C,by positivity,?_⟩
  filter_upwards [HD,Hwin,HX.eventually_ge_atTop 1] with j Hj hw hX z hz
  have hz0:0<z:=hl.trans_le hz.1
  have hx0:0<X α j:=by linarith
  have Hq:=q_scaled α j z hα (Hj.2.2 z hz0 (hz.2.trans hw))
  have Herror:=Hj.1 z (by rw [abs_of_pos hz0];exact hz.2.trans hw) 0 (by norm_num)
  rw [iteratedDeriv_zero,abs_of_pos hz0] at Herror
  have HE:‖E α j z‖≤D*(1+r)^5:=by
    refine Herror.trans ?_
    calc
      _ ≤ D*(1+r)^5/(X α j)^2:=by gcongr;exact hz.2
      _ ≤ _ := div_le_self (by positivity) (by nlinarith [hX])
  have Hnorm : ‖((Real.sqrt (X α j)*DualHahnCore.q α (z^2) j:ℝ):ℂ)‖≤C := by
    change ‖((Real.sqrt (HilbertActualWaveError.X α j)*DualHahnCore.q α (z^2) j:ℝ):ℂ)‖≤C
    rw [Hq]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_conj,norm_mul,norm_mul,phase_norm,one_mul]
    have H1:‖1+HilbertActualWaveError.E α j false z‖≤1+D*(1+r)^5 := by
      rw [E_false]
      exact (norm_add_le _ _).trans (by rw [norm_one];linarith)
    have H2:=mul_le_mul (HM z hz) H1 (norm_nonneg _) hM
    dsimp [C]
    linarith
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at Hnorm
  have hs:0<Real.sqrt (X α j):=Real.sqrt_pos.mpr hx0
  rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
  exact ((le_div_iff₀ hs).mpr (by linarith : |DualHahnCore.q α (z^2) j| *Real.sqrt (X α j)≤C)).trans_eq (by ring)

#print axioms B_cont
#print axioms local_wave_bound
end HilbertLocalWaveBound
