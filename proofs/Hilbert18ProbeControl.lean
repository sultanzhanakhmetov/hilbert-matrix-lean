import Hilbert18CosineRootControl
import Hilbert18ProbeUpper
open Filter Set
open scoped Topology
namespace Hilbert18ProbeControl
open Hilbert18CosineUniform Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18AmplitudeContinuous Hilbert18PhaseRoots Hilbert18PhaseSlope Hilbert18Statement HilbertTailFinal HilbertPivotLogBounds Hilbert18RootProductBound Hilbert18ProbeUpper
set_option maxHeartbeats 1500000

theorem theta_lipschitz (α B C u w:ℝ) (ha:1/2≤α) (hu:u∈Icc 0 B) (hw:w∈Icc 0 B) (huw:u≤w)
    (HC:∀ a∈Icc 0 B,|thetaSlope α a|≤C):|theta α w-theta α u|≤C*(w-u) := by
  have Hd (x:ℝ) (hx:x∈Icc u w):HasDerivWithinAt (theta α) (thetaSlope α x) (Icc u w) x:=(theta_deriv α x ha).hasDerivWithinAt
  have H:=norm_image_sub_le_of_norm_deriv_le_segment' Hd
    (C:=C) (fun x hx=>by rw [Real.norm_eq_abs];exact HC x ⟨hu.1.trans hx.1,hx.2.le.trans hw.2⟩) w ⟨huw,le_rfl⟩
  simpa [Real.norm_eq_abs] using H

theorem sin_lipschitz (x y:ℝ):|Real.sin x-Real.sin y|≤|x-y| := by
  rcases le_total y x with h|h
  · have Hd (t:ℝ) (ht:t∈Icc y x):HasDerivWithinAt Real.sin (Real.cos t) (Icc y x) t:=(Real.hasDerivAt_sin t).hasDerivWithinAt
    have H:=norm_image_sub_le_of_norm_deriv_le_segment' Hd
      (C:=1) (fun t ht=>by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _) x ⟨h,le_rfl⟩
    simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using H
  · have Hd (t:ℝ) (ht:t∈Icc x y):HasDerivWithinAt Real.sin (Real.cos t) (Icc x y) t:=(Real.hasDerivAt_sin t).hasDerivWithinAt
    have H:=norm_image_sub_le_of_norm_deriv_le_segment' Hd
      (C:=1) (fun t ht=>by rw [Real.norm_eq_abs];exact Real.abs_cos_le_one _) y ⟨h,le_rfl⟩
    rw [abs_sub_comm,abs_sub_comm x y]
    simpa [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)] using H

theorem cos_at_shift (t τ:ℝ) (hτ:Real.cos τ=0):|Real.cos t|=|Real.sin (t-τ)| := by
  have hsin:|Real.sin τ|=1:=by
    have h:=Real.sin_sq_add_cos_sq τ
    rw [hτ] at h
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith)
  conv_lhs=>rw [show t=(t-τ)+τ by ring,Real.cos_add,hτ,mul_zero,zero_sub,abs_neg,abs_mul,hsin,mul_one]

theorem probe_uniform (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∀ᶠ n:ℕ in atTop,∀ u∈Icc 0 B,Real.cos (phaseL α (Real.log (anchor α n)) u)=0 →
    ∀ s∈Icc 0 (Real.pi/2),u+s/Real.log (anchor α n)∈Icc 0 B →
    abs (abs (U α n (u+s/Real.log (anchor α n)))/regularAmplitude α u-Real.sin s)≤1/200 := by
  obtain ⟨C,hC,HC⟩:=theta_slope_bound α B ha
  obtain ⟨c,hc,Hc⟩:=amplitude_lower α B ha hB
  obtain ⟨D,hD,HD⟩:=scaled_cos_uniform α B ha hB
  have Huc:UniformContinuousOn (regularAmplitude α) (Icc 0 B):=
    isCompact_Icc.uniformContinuousOn_of_continuous (regularAmplitude_cont α B ha hB)
  obtain ⟨η,hη,Hη⟩:=Metric.uniformContinuousOn_iff.mp Huc (c/600) (by positivity)
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  have Herr:∀ᶠ n:ℕ in atTop,D/(anchor α n)^2≤c/600:=by
    have Ht := (tendsto_inv_atTop_zero.comp (anchor_tendsto α)).pow 2
    have HH := (Ht.const_mul D)
    have Hlim:Tendsto (fun n:ℕ=>D/(anchor α n)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using HH
    exact Hlim.eventually_le_const (by positivity)
  let T:=1+Real.pi/(2*η)+600*C*Real.pi/2
  filter_upwards [HD,Herr,Hlog.eventually_ge_atTop T] with n Hn Herror hT u hu hτ s hs hw
  let L:=Real.log (anchor α n)
  let w:=u+s/L
  let A:=regularAmplitude α u
  have hA:0<A:=regularAmplitude_pos α u ha
  have hAc:c≤A:=Hc u hu
  have hT':T≤L:=hT
  have hnon:0≤Real.pi/(2*η):=by positivity
  have hnon2:0≤600*C*Real.pi/2:=by positivity
  have hT1:0<L:=by dsimp [T] at hT';linarith
  have hds:0≤s/L:=div_nonneg hs.1 hT1.le
  have hdη:s/L<η:=by
    apply (div_lt_iff₀ hT1).mpr
    have H:Real.pi/(2*η)<L:=by dsimp [T] at hT';nlinarith [mul_nonneg hC Real.pi_pos.le]
    have H':Real.pi/2<η*L:=by
      have HH:Real.pi<(L*(2*η)) := (div_lt_iff₀ (by positivity)).mp H
      nlinarith
    linarith [hs.2]
  have Hdiff:|regularAmplitude α w-A|<c/600:=by
    have HH:=Hη w hw u hu
    rw [Real.dist_eq,Real.dist_eq,show w-u=s/L by dsimp [w];ring,abs_of_nonneg hds] at HH
    exact HH hdη
  have Hθ:|phaseL α L w-phaseL α L u-s|≤C*(s/L):=by
    have H:=theta_lipschitz α B C u w ha hu hw (by dsimp [w];linarith) HC
    have E:phaseL α L w-phaseL α L u-s=theta α w-theta α u:=by
      unfold phaseL w;field_simp [hT1.ne'];ring
    rw [E]
    exact H.trans_eq (by dsimp [w];ring)
  have Hθ':C*(s/L)≤1/600:=by
    have H1:600*C*(Real.pi/2)≤L:=by dsimp [T] at hT';linarith
    have H2:=mul_le_mul_of_nonneg_left hs.2 hC
    rw [show C*(s/L)=C*s/L by ring]
    apply (div_le_iff₀ hT1).mpr
    linarith
  have Hsin:0≤Real.sin s:=Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2,Real.pi_pos])
  have Hcos:abs (abs (Real.cos (phaseL α L w))-Real.sin s)≤1/600:=by
    rw [cos_at_shift _ _ hτ,← abs_of_nonneg Hsin]
    exact (abs_abs_sub_abs_le_abs_sub _ _).trans ((sin_lipschitz _ _).trans (Hθ.trans Hθ'))
  have HE:=Hn w hw
  change |U α n w-regularAmplitude α w*Real.cos (w*L+theta α w)|≤D/(anchor α n)^2 at HE
  rw [mul_comm w L,← show phaseL α L w=L*w+theta α w from rfl] at HE
  have H0:abs (abs (U α n w)-regularAmplitude α w*abs (Real.cos (phaseL α L w)))≤c/600:=by
    have H:=abs_abs_sub_abs_le_abs_sub (U α n w) (regularAmplitude α w*Real.cos (phaseL α L w))
    rw [abs_mul,abs_of_pos (regularAmplitude_pos α w ha)] at H
    exact H.trans (HE.trans Herror)
  have H1:abs (regularAmplitude α w*abs (Real.cos (phaseL α L w))-A*abs (Real.cos (phaseL α L w)))≤c/600:=by
    rw [← sub_mul,abs_mul,abs_of_nonneg (abs_nonneg _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans Hdiff.le
  have H2:abs (A*abs (Real.cos (phaseL α L w))-A*Real.sin s)≤A/600:=by
    rw [← mul_sub,abs_mul,abs_of_pos hA]
    exact (mul_le_mul_of_nonneg_left Hcos hA.le).trans_eq (by ring)
  change abs (abs (U α n w)/A-Real.sin s)≤_
  rw [show |U α n w|/A-Real.sin s=(|U α n w|-A*Real.sin s)/A by field_simp [hA.ne'],abs_div,abs_of_pos hA]
  apply (div_le_iff₀ hA).mpr
  have E:|U α n w|-A*Real.sin s=(|U α n w|-regularAmplitude α w*|Real.cos (phaseL α L w)|)+(regularAmplitude α w*|Real.cos (phaseL α L w)|-A*|Real.cos (phaseL α L w)|)+(A*|Real.cos (phaseL α L w)|-A*Real.sin s):=by ring
  rw [E]
  refine ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ?_
  linarith [H0,H1,H2,hAc]

#print axioms theta_lipschitz
#print axioms sin_lipschitz
#print axioms cos_at_shift
#print axioms probe_uniform
end Hilbert18ProbeControl
