import HilbertPivotLogBounds
import PositiveDeterminantAsymptotic
open Filter Set
open scoped Topology
namespace HilbertAnchorLog
open HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1000000

theorem anchor_log_shift (α:ℝ) :
    Tendsto (fun n:ℕ=>Real.log (anchor α n)-Real.log (n:ℝ)) atTop (𝓝 0) := by
  let c:=α/2-1/2
  have HI : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have HF : Tendsto (fun n:ℕ=>1+c*(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).add (HI.const_mul c)
  have HL : Tendsto (fun n:ℕ=>Real.log (1+c*(n:ℝ)⁻¹)) atTop (𝓝 0) := by
    simpa using (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp HF
  apply HL.congr'
  filter_upwards [(anchor_tendsto α).eventually_gt_atTop 0,eventually_ge_atTop (1:ℕ)] with n hN hn
  have hnp : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have E : anchor α n/(n:ℝ)=1+c*(n:ℝ)⁻¹ := by
    unfold anchor HilbertActualWaveError.X c
    field_simp [hnp.ne']
    ring
  rw [← E,Real.log_div hN.ne' hnp.ne']

theorem log_coeff_unique (f:ℕ→ℝ) (r s L K:ℝ)
    (H1:Tendsto (fun n:ℕ=>f n+r*Real.log (n:ℝ)) atTop (𝓝 L))
    (H2:Tendsto (fun n:ℕ=>f n-s*Real.log (n:ℝ)) atTop (𝓝 K)) : r= -s ∧ L=K := by
  have H := H1.sub H2
  have H' : Tendsto (fun n:ℕ=>(r+s)*Real.log (n:ℝ)) atTop (𝓝 (L-K)) := by
    apply H.congr
    intro n
    ring
  have Hlog:Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have Hrs:r+s=0 := by
    by_contra hne
    have Hdiv : Tendsto (fun n:ℕ=>((r+s)*Real.log (n:ℝ))/(r+s)) atTop (𝓝 ((L-K)/(r+s))) := H'.div_const _
    have HlogL : Tendsto (fun n:ℕ=>Real.log (n:ℝ)) atTop (𝓝 ((L-K)/(r+s))) := by
      apply Hdiv.congr
      intro n
      field_simp [hne]
    exact not_tendsto_nhds_of_tendsto_atTop Hlog _ HlogL
  have hcoeff:r= -s:=by linarith
  refine ⟨hcoeff,?_⟩
  rw [hcoeff] at H1
  have H1' : Tendsto (fun n:ℕ=>f n-s*Real.log (n:ℝ)) atTop (𝓝 L) := by
    apply H1.congr
    intro n
    ring
  exact tendsto_nhds_unique H1' H2

#print axioms anchor_log_shift
#print axioms log_coeff_unique
end HilbertAnchorLog
