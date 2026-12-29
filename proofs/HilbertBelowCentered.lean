import HilbertBelowMain
import HilbertCriticalConstants
import HilbertPivotLogBounds
open Set Filter
open scoped Topology
namespace HilbertBelowCentered
open HilbertBelowMain HilbertBelowKernel HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1500000

theorem anchor_ratio (α:ℝ):Tendsto (fun n:ℕ=>anchor α n/(n:ℝ)) atTop (𝓝 1):=by
  have Hn:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have H:=((tendsto_inv_atTop_zero.comp Hn).const_mul ((α-1)/2)).const_add 1
  simp only [mul_zero,add_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
  have hn':0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  unfold anchor HilbertActualWaveError.X
  simp only [Function.comp_apply]
  field_simp [hn'.ne']
  <;> ring

theorem below_main_centered (d α:ℝ) (hd:0<d) (hd1:d<1) (hα:1/2≤α):
    Tendsto (fun n:ℕ=>detHilbert n α (Real.cos (Real.pi*d))/((anchor α n)^(w0 d)*C d α)) atTop (𝓝 1):=by
  have H:=below_main_n d α hd hd1 hα
  have Hr: Tendsto (fun n:ℕ=>(anchor α n/(n:ℝ))^(w0 d)) atTop (𝓝 1):=by
    simpa using ((Real.continuousAt_rpow_const 1 (w0 d) (Or.inl one_ne_zero)).tendsto.comp (anchor_ratio α))
  have HH:=H.div Hr one_ne_zero
  simp only [div_one] at HH
  apply HH.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ),(HilbertPivotLogBounds.anchor_tendsto α).eventually_ge_atTop 1] with n hn hN
  have hnp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hNp:0<anchor α n:=by linarith
  have hC:0<C d α:=Real.exp_pos _
  simp only [Pi.div_apply]
  rw [Real.div_rpow hNp.le hnp.le]
  field_simp [(Real.rpow_pos_of_pos hnp _).ne',(Real.rpow_pos_of_pos hNp _).ne',hC.ne']

theorem w_exponent (β:ℝ):w0 (Real.arccos β/Real.pi)=
      -Real.arcsin β/(2*Real.pi)-(Real.arcsin β)^2/(2*Real.pi^2):=by
  exact HilbertCriticalConstants.below_exponent β

theorem below_main_beta (β α:ℝ) (hb0:-1<β) (hb1:β<1) (hα:1/2≤α):
    let d:=Real.arccos β/Real.pi
    Tendsto (fun n:ℕ=>detHilbert n α β/((anchor α n)^(w0 d)*C d α)) atTop (𝓝 1):=by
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
  have E:Real.cos (Real.pi*d)=β:=by
    unfold d;rw [show Real.pi*(Real.arccos β/Real.pi)=Real.arccos β by field_simp [Real.pi_ne_zero],Real.cos_arccos hb0.le hb1.le]
  simpa only [E] using below_main_centered d α hd hd1 hα

#print axioms anchor_ratio
#print axioms below_main_centered
#print axioms w_exponent
#print axioms below_main_beta
end HilbertBelowCentered
