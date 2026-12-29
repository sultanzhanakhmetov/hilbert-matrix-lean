import HilbertCriticalCoalescence
import HilbertCriticalLocalHalf
import Mathlib.Analysis.Calculus.MeanValue
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertCriticalLocalGeneral
open HilbertCriticalRegularAmplitude HilbertCriticalCoalescence HilbertWaveLemma HilbertWaveFrequency
set_option maxHeartbeats 1500000

theorem A_local_lipschitz (α:ℝ) (hα:1/2<α) :
    ∃ r C:ℝ,0<r ∧ r≤1 ∧ 0<C ∧ ∀ x∈Icc 0 r,‖A α x-A α 0‖≤C*x := by
  obtain ⟨C,hC,HC⟩:=((A_diff α hα 0).isBigO_sub).exists_pos
  have HH : ∀ᶠ x:ℝ in 𝓝 0,‖A α x-A α 0‖≤C*‖x-0‖ := HC.bound
  rw [Metric.eventually_nhds_iff_ball] at HH
  obtain ⟨ε,hε,Hε⟩:=HH
  let r:=min (ε/2) 1
  have hr:0<r:=lt_min (by positivity) (by norm_num)
  refine ⟨r,C,hr,min_le_right _ _,hC,?_⟩
  intro x hx
  have Hx: x∈Metric.ball (0:ℝ) ε := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hx.1]
    exact lt_of_le_of_lt (hx.2.trans (min_le_left _ _)) (by linarith)
  simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using Hε x Hx

theorem phase_local_lip (L x:ℝ) (hx:0≤x) :
    ‖phase L x-1‖≤|L| *x := by
  have H:= (convex_Icc (0:ℝ) x).norm_image_sub_le_of_norm_deriv_le
    (f:=phase L) (fun t _=>(phase_hasDeriv L t).differentiableAt)
    (fun t _=>by rw [(phase_hasDeriv L t).deriv,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,phase_norm,mul_one,mul_one])
    (show 0∈Icc 0 x from ⟨le_rfl,hx⟩) (show x∈Icc 0 x from ⟨hx,le_rfl⟩)
  simpa [phase,Real.norm_eq_abs,abs_of_nonneg hx] using H

theorem local_general_bound (α:ℝ) (hα:1/2<α) :
    ∃ r C:ℝ,0<r ∧ 0<C ∧ ∀ᶠ j:ℕ in atTop,∀ x∈Icc 0 r,
      |DualHahnCore.q α (x^2) j|≤C*(1+Real.log (X α j))*Real.sqrt (1/X α j) := by
  obtain ⟨r,J,hr,hr1,hJ,HJ⟩:=A_local_lipschitz α hα
  obtain ⟨D,hD,HD⟩:=wave_lemma α hα.le
  let M:=D*(1+r)^5
  have hM:0≤M:=by dsimp [M];positivity
  let g:=‖A α 0‖
  have hg:0≤g:=norm_nonneg _
  let C:=1+(J+g)*(1+M)+g*M
  have HX:Tendsto (X α) atTop atTop:=by unfold X;exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  have Hwin:∀ᶠ j:ℕ in atTop,r≤2*(X α j)^(1/8:ℝ) := by
    have H:=(tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp HX
    filter_upwards [H.eventually_ge_atTop r] with j hj
    change r≤(X α j)^(1/8:ℝ) at hj
    linarith
  refine ⟨r,C,hr,by dsimp [C];positivity,?_⟩
  filter_upwards [HD,Hwin,HX.eventually_ge_atTop 1,HilbertWaveLocalSmooth.error_smooth_index α] with j Hj hw hX Hsm
  let y:=X α j
  have hy:0<y:=by dsimp [y];linarith
  have hlog:0≤Real.log y:=Real.log_nonneg hX
  have Ebd (x:ℝ) (hx: x∈Icc 0 r) (i:ℕ) (hi:i≤5):‖iteratedDeriv i (E α j) x‖≤M := by
    have H := Hj.1 x (by rw [abs_of_nonneg hx.1];exact hx.2.trans hw) i hi
    rw [abs_of_nonneg hx.1] at H
    refine H.trans ?_
    calc
      _ ≤ D*(1+r)^5/y^2:=by gcongr <;> linarith [hx.1,hx.2]
      _ ≤ _:=div_le_self hM (by nlinarith [show 1≤y from hX])
  have Ediff (x:ℝ) (hx:x∈Icc 0 r):DifferentiableAt ℝ (E α j) x:=by
    apply (Hsm x ?_).differentiableAt (by norm_num)
    change |x|<3*y^(1/8:ℝ)
    rw [abs_of_nonneg hx.1]
    exact (hx.2.trans hw).trans_lt (by nlinarith [Real.rpow_pos_of_pos hy (1/8:ℝ)])
  have H0:(P α j 0).im=0:=by
    have HE:=congrArg Complex.im (Hj.2.1 0)
    simp at HE
    have HE0:(E α j 0).im=0:=by linarith
    simp [P,A_zero,phase,Complex.mul_im,HE0]
  have Hpos : ∀ x∈Ioo 0 r,|DualHahnCore.q α (x^2) j|≤C*(1+Real.log y)*Real.sqrt (1/y) := by
    intro x hx
    have hxI : x∈Icc 0 r:=⟨hx.1.le,hx.2.le⟩
    have Hw0 : 0∈Icc (0:ℝ) r:=⟨le_rfl,hr.le⟩
    have HE:‖E α j x-E α j 0‖≤M*x:=by
      have H:=(convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_deriv_le Ediff
        (fun z hz=>by simpa only [iteratedDeriv_one] using Ebd z hz 1 (by norm_num)) Hw0 hxI
      simpa [Real.norm_eq_abs,abs_of_nonneg hx.1.le] using H
    have H1:‖1+E α j x‖≤1+M:=(norm_add_le _ _).trans (by rw [norm_one]; linarith [show ‖E α j x‖≤M by simpa using Ebd x hxI 0 (by norm_num)])
    have HP : P α j x-P α j 0=(A α x-A α 0)*phase (Real.log y) x*(1+E α j x)+
        A α 0*(phase (Real.log y) x-1)*(1+E α j x)+A α 0*(E α j x-E α j 0) := by
      unfold P
      dsimp [y]
      simp [phase]
      ring
    have H2:‖P α j x-P α j 0‖≤C*(1+Real.log y)*x:=by
      rw [HP]
      calc
        _ ≤ ‖(A α x-A α 0)*phase (Real.log y) x*(1+E α j x)‖+
          ‖A α 0*(phase (Real.log y) x-1)*(1+E α j x)‖+‖A α 0*(E α j x-E α j 0)‖:=
          (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
        _ ≤ (J*x)*(1+M)+g*(Real.log y*x)*(1+M)+g*(M*x):=by
          simp only [norm_mul,phase_norm,mul_one]
          exact add_le_add (add_le_add
            (mul_le_mul (HJ x hxI) H1 (norm_nonneg _) (by exact mul_nonneg hJ.le hx.1.le))
            (mul_le_mul (mul_le_mul_of_nonneg_left (by simpa [abs_of_nonneg hlog] using phase_local_lip (Real.log y) x hx.1.le) hg) H1 (norm_nonneg _) (mul_nonneg hg (mul_nonneg hlog hx.1.le))))
            (mul_le_mul_of_nonneg_left HE hg)
        _ ≤ _:=by
          have Hc1 : J*(1+M)+g*M≤C := by dsimp [C];nlinarith [mul_nonneg hg (by positivity : 0≤1+M)]
          have Hc2 : g*(1+M)≤C := by dsimp [C];nlinarith [mul_nonneg hJ.le (by positivity : 0≤1+M),mul_nonneg hg hM]
          calc
            _ = (J*(1+M)+g*M+g*(1+M)*Real.log y)*x:=by ring
            _ ≤ (C+C*Real.log y)*x:=mul_le_mul_of_nonneg_right (add_le_add Hc1 (mul_le_mul_of_nonneg_right Hc2 hlog)) hx.1.le
            _ = _:=by ring
    have Hq:=scaled_wave_im α hα.le j x hx.1 (Hj.2.2 x hx.1 (hx.2.le.trans hw))
    have Hi : |(P α j x).im|≤C*(1+Real.log y)*x:=by
      have H:=Complex.abs_im_le_norm (P α j x-P α j 0)
      rw [Complex.sub_im,H0,sub_zero] at H
      exact H.trans H2
    have Hnorm : Real.sqrt y*|DualHahnCore.q α (x^2) j|≤C*(1+Real.log y):=by
      rw [← abs_of_nonneg (Real.sqrt_nonneg y),← abs_mul,show Real.sqrt y*DualHahnCore.q α (x^2) j=(P α j x).im/x from Hq,abs_div,abs_of_pos hx.1]
      exact (div_le_iff₀ hx.1).mpr Hi
    rw [Real.sqrt_div (by norm_num:0≤(1:ℝ)),Real.sqrt_one]
    have hs:=Real.sqrt_pos.mpr hy
    exact ((le_div_iff₀ hs).mpr (by linarith : |DualHahnCore.q α (x^2) j| *Real.sqrt y≤C*(1+Real.log y))).trans_eq (by ring)
  have Hclosed : IsClosed {x:ℝ | |DualHahnCore.q α (x^2) j|≤C*(1+Real.log y)*Real.sqrt (1/y)} :=
    isClosed_le ((DualHahnOrthogonality.q_continuous α j).comp (by fun_prop)).abs continuous_const
  have HC:=Hclosed.closure_subset_iff.mpr Hpos
  rw [closure_Ioo hr.ne] at HC
  exact HC
#print axioms A_local_lipschitz
#print axioms phase_local_lip
#print axioms local_general_bound
end HilbertCriticalLocalGeneral
