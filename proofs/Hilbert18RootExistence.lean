import Hilbert18FrequencyZeros
import Hilbert18CosineRootControl
open Filter Set
open scoped Topology
namespace Hilbert18RootExistence
open Hilbert18CosineUniform Hilbert18CosineRootControl Hilbert18RootCountProduct Hilbert18FrequencyZeros Hilbert18AmplitudeContinuous Hilbert18PhaseRoots Hilbert18Statement Hilbert18PhaseSlope HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

theorem U_continuous (α:ℝ) (n:ℕ) (hN:0<anchor α n):Continuous (U α n) := by
  have Hs:Continuous (Hilbert18CosineUniform.scale α):=by unfold Hilbert18CosineUniform.scale;split_ifs <;> fun_prop
  have Hp:Continuous (fun a:ℝ=>(anchor α n)^(-HilbertStatement.exponent a)):=by simp_rw [Real.rpow_def_of_pos hN];unfold HilbertStatement.exponent;fun_prop
  have Hd:Continuous (fun a:ℝ=>HilbertStatement.detHilbert n α (Real.cosh (Real.pi*a))):=by unfold HilbertStatement.detHilbert;fun_prop
  exact (Hs.mul Hp).mul Hd

theorem root_between (f:ℝ→ℝ) (x y:ℝ) (hxy:x<y) (HC:Continuous f)
    (H: f x*f y<0):∃ t∈Ioo x y,f t=0 := by
  have hfx:f x≠0:=by intro h;rw [h,zero_mul] at H;linarith
  have hfy:f y≠0:=by intro h;rw [h,mul_zero] at H;linarith
  have Hex:∃ t∈Icc x y,f t=0:=by
    rcases lt_or_gt_of_ne hfx with h|h
    · have hy:0<f y:=pos_of_mul_neg_left (by simpa [mul_comm] using H) h.le
      exact intermediate_value_Icc hxy.le HC.continuousOn ⟨h.le,hy.le⟩
    · have hy:f y<0:=neg_of_mul_neg_right H h.le
      exact intermediate_value_Icc' hxy.le HC.continuousOn ⟨hy.le,h.le⟩
  obtain ⟨t,ht,he⟩:=Hex
  refine ⟨t,⟨lt_of_le_of_ne ht.1 (Ne.symm (fun ht=>hfx (by rwa [ht] at he))),lt_of_le_of_ne ht.2 (fun ht=>hfy (by rwa [ht] at he))⟩,he⟩

theorem phase_endpoint_cos (τ:ℝ) (hτ:Real.cos τ=0):
    Real.cos (τ-Real.pi/4)*Real.cos (τ+Real.pi/4)<0 ∧
      |Real.cos (τ-Real.pi/4)|≥1/2 ∧ |Real.cos (τ+Real.pi/4)|≥1/2 := by
  have Hs:|Real.sin τ|=1:=by
    have H:=Real.sin_sq_add_cos_sq τ
    rw [hτ] at H
    exact (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp (by rw [sq_abs];nlinarith)
  have He1:Real.cos (τ-Real.pi/4)=Real.sin τ*(Real.sqrt 2/2):=by rw [Real.cos_sub,hτ,zero_mul,zero_add,Real.sin_pi_div_four]
  have He2:Real.cos (τ+Real.pi/4)=-(Real.sin τ*(Real.sqrt 2/2)):=by rw [Real.cos_add,hτ,zero_mul,zero_sub,Real.sin_pi_div_four]
  rw [He1,He2]
  have hne:Real.sin τ*(Real.sqrt 2/2)≠0:=mul_ne_zero (by intro h;rw [h,abs_zero] at Hs;norm_num at Hs) (by positivity)
  have H:1/2≤Real.sqrt 2/2:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(2:ℝ)),Real.sqrt_nonneg 2]
  refine ⟨by nlinarith [mul_self_pos.mpr hne],?_,?_⟩
  · rwa [abs_mul,Hs,one_mul,abs_of_nonneg (by positivity)]
  · rwa [abs_neg,abs_mul,Hs,one_mul,abs_of_nonneg (by positivity)]

theorem existence_eventual (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∀ᶠ n:ℕ in atTop,∀ x∈Icc 0 B,∀ y∈Icc 0 B,∀ τ:ℝ,
    x<y → Real.cos τ=0 →
    phaseL α (Real.log (anchor α n)) x=τ-Real.pi/4 →
    phaseL α (Real.log (anchor α n)) y=τ+Real.pi/4 →
    ∃ i:Fin (Fintype.card (Fin n)),freqAt α n i∈Ioo x y := by
  obtain ⟨D,hD,HD⟩:=scaled_cos_uniform α B ha hB
  obtain ⟨c,hc,Hc⟩:=amplitude_lower α B ha hB
  have Hsmall:∀ᶠ n:ℕ in atTop,D/(anchor α n)^2<c/2:=by
    have HT:=((tendsto_inv_atTop_zero.comp (anchor_tendsto α)).pow 2).const_mul D
    have Hlim:Tendsto (fun n:ℕ=>D/(anchor α n)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using HT
    exact Hlim.eventually_lt_const (by positivity)
  filter_upwards [HD,Hsmall,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn Herr hN x hx y hy τ hxy hτ Hx Hy
  have hNp:0<anchor α n:=by linarith
  obtain ⟨Hs,H1,H2⟩:=phase_endpoint_cos τ hτ
  have HE (t:ℝ) (ht:t∈Icc 0 B):|U α n t-regularAmplitude α t*Real.cos (phaseL α (Real.log (anchor α n)) t)|<c/2:=by
    have H:=Hn t ht
    change |U α n t-regularAmplitude α t*Real.cos (t*Real.log (anchor α n)+theta α t)|≤_ at H
    unfold phaseL
    rw [mul_comm (Real.log (anchor α n))]
    exact H.trans_lt Herr
  have Hpx:=HE x hx
  have Hpy:=HE y hy
  rw [Hx] at Hpx
  rw [Hy] at Hpy
  have Hsame (t v:ℝ) (ht:t∈Icc 0 B) (hv:|v|≥1/2)
      (herr:|U α n t-regularAmplitude α t*v|<c/2):0<U α n t*v := by
    have Ht:=Hc t ht
    rcases le_or_gt 0 v with hv0|hv0
    · rw [abs_of_nonneg hv0] at hv
      have Hm:c/2≤regularAmplitude α t*v:=by nlinarith [mul_nonneg (sub_nonneg.mpr Ht) (show 0≤v-1/2 by linarith)]
      exact mul_pos (by linarith [(abs_lt.mp herr).1]) (by linarith)
    · rw [abs_of_neg hv0] at hv
      have Hm:regularAmplitude α t*v≤ -(c/2):=by nlinarith [mul_nonneg (sub_nonneg.mpr Ht) (show 0≤-v-1/2 by linarith)]
      exact mul_pos_of_neg_of_neg (by linarith [(abs_lt.mp herr).2]) hv0
  have Hsx:=Hsame x _ hx H1 Hpx
  have Hsy:=Hsame y _ hy H2 Hpy
  have Hprod:U α n x*U α n y<0:=by
    by_contra! H
    have Hm:=mul_pos Hsx Hsy
    have Hneg:=mul_nonpos_of_nonneg_of_nonpos H Hs.le
    nlinarith
  obtain ⟨r,hr,Hr⟩:=root_between _ x y hxy (U_continuous α n hNp) Hprod
  obtain ⟨i,hi⟩:=(U_zero_iff_freq α n ha hNp r (hx.1.trans_lt hr.1)).mp Hr
  exact ⟨i,hi.symm ▸ hr⟩

#print axioms U_continuous
#print axioms root_between
#print axioms phase_endpoint_cos
#print axioms existence_eventual
end Hilbert18RootExistence
