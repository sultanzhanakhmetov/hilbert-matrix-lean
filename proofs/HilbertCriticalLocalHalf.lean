import HilbertCriticalHalfWave
import HilbertLocalWaveBound
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCriticalLocalHalf
open HilbertCriticalHalfWave HilbertWaveDensity HilbertWaveFrequency HilbertWaveLemma HilbertWaveEntryPointwise
set_option maxHeartbeats 1500000

theorem Bh_cont : Continuous Bh := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have HG : ContinuousAt (fun y:ℝ=>Gamma ((1/2:ℂ)+(y:ℂ)*I)) x := by
    apply (Complex.differentiableAt_Gamma _ (fun m hm=>?_)).continuousAt.comp
      (by fun_prop : ContinuousAt (fun y:ℝ=>(1/2:ℂ)+(y:ℂ)*I) x)
    have H:=congrArg Complex.re hm
    simp at H
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  exact (by fun_prop : ContinuousAt (fun y:ℝ=>Complex.exp (((y*Real.log 4:ℝ):ℂ)*I)) x).div (HG.const_mul 2)
    (mul_ne_zero (by norm_num) (Gamma_ne_zero_of_re_pos (by simp)))

theorem local_half_bound (r:ℝ) (hr:0<r) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,∀ x∈Icc 0 r,|DualHahnCore.q (1/2) (x^2) j|≤C*Real.sqrt (1/X (1/2) j) := by
  obtain ⟨D,hD,HD⟩:=wave_lemma (1/2) (by norm_num)
  have Hcont : ContinuousOn (fun x:ℝ=>‖Bh x‖) (Icc 0 r) := Bh_cont.norm.continuousOn
  obtain ⟨x,hx,hmax⟩:=isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hr.le) Hcont
  let M:=‖Bh x‖
  have HM : ∀ z∈Icc 0 r,‖Bh z‖≤M:=fun z hz=>hmax hz
  have HX : Tendsto (X (1/2)) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop ((1/2:ℝ)/2) tendsto_natCast_atTop_atTop
  have Hwin : ∀ᶠ j:ℕ in atTop,r≤2*(X (1/2) j)^(1/8:ℝ) := by
    have H:=(tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp HX
    filter_upwards [H.eventually_ge_atTop r] with j hj
    change r≤(X (1/2) j)^(1/8:ℝ) at hj
    linarith
  let C:=1+2*M*(1+D*(1+r)^5)
  have hM:0≤M:=norm_nonneg _
  refine ⟨C,by positivity,?_⟩
  filter_upwards [HD,Hwin,HX.eventually_ge_atTop 1] with j Hj hw hX
  have Hpos : ∀ z∈Ioo 0 r, |DualHahnCore.q (1/2) (z^2) j|≤C*Real.sqrt (1/X (1/2) j) := by
    intro z hz
    have hz0:0<z:=hz.1
    have hx0:0<X (1/2) j:=by linarith
    have Hq:=q_scaled (1/2) j z (by norm_num) (Hj.2.2 z hz0 (hz.2.le.trans hw))
    have Herror:=Hj.1 z (by rw [abs_of_pos hz0];exact hz.2.le.trans hw) 0 (by norm_num)
    rw [iteratedDeriv_zero,abs_of_pos hz0] at Herror
    have HE:‖E (1/2) j z‖≤D*(1+r)^5:=by
      refine Herror.trans ?_
      calc
        _ ≤ D*(1+r)^5/(X (1/2) j)^2:=by gcongr;exact hz.2.le
        _ ≤ _ := div_le_self (by positivity) (by nlinarith [hX])
    have Hnorm : ‖((Real.sqrt (X (1/2) j)*DualHahnCore.q (1/2) (z^2) j:ℝ):ℂ)‖≤C := by
      change ‖((Real.sqrt (HilbertActualWaveError.X (1/2) j)*DualHahnCore.q (1/2) (z^2) j:ℝ):ℂ)‖≤C
      rw [Hq,B_half_eq z hz0]
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_conj,norm_mul,norm_mul,phase_norm,one_mul]
      have H1:‖1+HilbertActualWaveError.E (1/2) j false z‖≤1+D*(1+r)^5 := by
        rw [E_false]
        exact (norm_add_le _ _).trans (by rw [norm_one];linarith)
      have H2:=mul_le_mul (HM z ⟨hz.1.le,hz.2.le⟩) H1 (norm_nonneg _) hM
      dsimp [C]
      linarith
    rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at Hnorm
    have hs:0<Real.sqrt (X (1/2) j):=Real.sqrt_pos.mpr hx0
    rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
    exact ((le_div_iff₀ hs).mpr (by linarith : |DualHahnCore.q (1/2) (z^2) j| *Real.sqrt (X (1/2) j)≤C)).trans_eq (by ring)

  have Hclosed : IsClosed {z:ℝ | |DualHahnCore.q (1/2) (z^2) j|≤C*Real.sqrt (1/X (1/2) j)} :=
    isClosed_le ((DualHahnOrthogonality.q_continuous (1/2) j).comp (by fun_prop)).abs continuous_const
  have HC := Hclosed.closure_subset_iff.mpr Hpos
  rw [closure_Ioo hr.ne] at HC
  exact HC

#print axioms Bh_cont
#print axioms local_half_bound
end HilbertCriticalLocalHalf
