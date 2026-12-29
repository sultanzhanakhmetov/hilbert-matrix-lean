import Hilbert18RootProductBound
import PositiveHilbertFactor
open Filter Set
open scoped Topology
namespace Hilbert18SelectedRatio
open Hilbert18RootProductBound PositiveHilbertFactor
set_option maxHeartbeats 1500000

noncomputable def scaledRatio (h:ℝ) (p:ℝ×ℝ):ℝ :=
    (sd (p.1*(p.2-2*h))*(p.2-2*h))^2 /
      |(sd (p.1*(p.2-h))*(p.2-h))*(sd (p.1*(p.2-3*h))*(p.2-3*h))|

theorem scaledRatio_cont (h:ℝ) (hh:0<h):ContinuousAt (scaledRatio h) (0,0) := by
  unfold scaledRatio
  have H(k:ℝ):Continuous (fun p:ℝ×ℝ=>sd (p.1*(p.2-k*h))*(p.2-k*h)):=by
    exact (sd_continuous.comp (continuous_fst.mul (continuous_snd.sub continuous_const))).mul (continuous_snd.sub continuous_const)
  have H1 := H 1
  simp only [one_mul] at H1
  apply ((H 2).pow 2).continuousAt.div (H1.mul (H 3)).abs.continuousAt
  simp only [Prod.fst,Prod.snd,zero_sub,one_mul,zero_mul,sd,if_true,abs_ne_zero]
  have hc:c≠0:=c_pos.ne'
  exact mul_ne_zero (mul_ne_zero hc (neg_ne_zero.mpr hh.ne')) (mul_ne_zero hc (neg_ne_zero.mpr (mul_ne_zero (by norm_num) hh.ne')))

theorem scaledRatio_zero (h:ℝ) (hh:0<h):scaledRatio h (0,0)=4/3 := by
  unfold scaledRatio
  simp only [zero_mul,zero_sub,sd,if_true,one_mul]
  rw [abs_of_pos (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg c_pos (by linarith)) (mul_neg_of_pos_of_neg c_pos (by linarith)))]
  field_simp [c_pos.ne',hh.ne']
  <;> ring

theorem scaledRatio_lower (h:ℝ) (hh:0<h):∃ η>0,∀ l e:ℝ,|l|<η → |e|<η → 13/10≤scaledRatio h (l,e) := by
  have HC:=scaledRatio_cont h hh
  have H:∀ᶠ p in 𝓝 ((0,0):ℝ×ℝ), (13/10:ℝ)<scaledRatio h p:=HC.tendsto.eventually_const_lt (by rw [scaledRatio_zero h hh];norm_num)
  obtain ⟨η,hη,Hη⟩:=Metric.mem_nhds_iff.mp H
  refine ⟨η,hη,?_⟩
  intro l e hl he
  have HM:(l,e)∈Metric.ball ((0,0):ℝ×ℝ) η:=by
    rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero]
    exact max_lt hl he
  exact (Hη HM).le

theorem scaledRatio_identity (h l e u:ℝ) (hl:0<l):
    mid (minus (u+l*e)) (u+l*(2*h)) (l*h)=scaledRatio h (l,e) := by
  unfold mid minus scaledRatio
  have E1:u+l*e-(u+l*(2*h)-l*h)=l*(e-h):=by ring
  have E2:u+l*e-(u+l*(2*h))=l*(e-2*h):=by ring
  have E3:u+l*e-(u+l*(2*h)+l*h)=l*(e-3*h):=by ring
  rw [E1,E2,E3]
  change Real.sinh (c*(l*(e-2*h)))^2/|Real.sinh (c*(l*(e-h)))*Real.sinh (c*(l*(e-3*h)))|=_
  rw [← sd_mul,← sd_mul,← sd_mul]
  simp only [Prod.fst,Prod.snd]
  have E4(k:ℝ):sd (l*(e-k*h))*(l*(e-k*h))=l*(sd (l*(e-k*h))*(e-k*h)):=by ring
  rw [E4 2,show sd (l*(e-h))*(l*(e-h))=l*(sd (l*(e-h))*(e-h)) by ring,E4 3,mul_pow,show l*(sd (l*(e-h))*(e-h))*(l*(sd (l*(e-3*h))*(e-3*h)))=l^2*((sd (l*(e-h))*(e-h))*(sd (l*(e-3*h))*(e-3*h))) by ring,abs_mul,abs_of_nonneg (sq_nonneg l)]
  rw [mul_div_mul_left _ _ (pow_ne_zero _ hl.ne')]

#print axioms scaledRatio_cont
#print axioms scaledRatio_zero
#print axioms scaledRatio_lower
#print axioms scaledRatio_identity
end Hilbert18SelectedRatio
