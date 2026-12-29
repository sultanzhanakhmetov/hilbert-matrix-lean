import ReferenceGFIdentity
import HilbertDarbouxGeneratingLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
open Filter Set Complex
open scoped Topology ENNReal NNReal
namespace HilbertPollaczekComplex
open HilbertCenteredBinomial HilbertDarbouxGeneratingLimit ReferenceGlobalSeries
set_option maxHeartbeats 1000000

noncomputable def K (a : ℝ) (z : ℂ) := (1-I*z)^(-v a)*(1+I*z)^(-s a)

noncomputable def pseries (a : ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (fun n => (ReferencePollaczek.p a n:ℂ))

theorem pseries_inside (a : ℝ) (z : ℂ) (hz : ‖z‖<1) : z∈EMetric.ball 0 (pseries a).radius := by
  obtain ⟨r,hr,hr1⟩ := exists_between hz
  have hr0 : 0<r := (norm_nonneg _).trans_lt hr
  let rN : ℝ≥0 := ⟨r,hr0.le⟩
  have H := p_poly_summable a r (by rwa [abs_of_pos hr0])
  have Hn := H.norm
  have Hn' : Summable (fun n => ‖pseries a n‖*r^n) := by
    simpa [pseries,FormalMultilinearSeries.ofScalars_norm,norm_mul,norm_pow,abs_of_pos hr0,Real.norm_eq_abs] using Hn
  have hrad : (rN:ℝ≥0∞)≤(pseries a).radius := (pseries a).le_radius_of_summable (r:=rN) Hn'
  have HH : (‖z‖₊:ℝ≥0∞)<(pseries a).radius := lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr (by exact_mod_cast hr)) hrad
  simpa [EMetric.mem_ball,edist_eq_enorm_sub] using HH

theorem pseries_hassum (a : ℝ) (z : ℂ) (hz : ‖z‖<1) :
    HasSum (fun n : ℕ => (ReferencePollaczek.p a n:ℂ)*z^n) ((pseries a).sum z) := by
  simpa [pseries,FormalMultilinearSeries.ofScalars_apply_eq,smul_eq_mul,mul_comm] using
    (pseries a).hasSum (pseries_inside a z hz)

theorem slit_minus (z : ℂ) (hz : ‖z‖<1) : 1-I*z∈slitPlane := by
  have H : ‖I*z‖<1 := by simpa [norm_mul] using hz
  exact HilbertBinomialPower.powF_slit _ H

theorem slit_plus (z : ℂ) (hz : ‖z‖<1) : 1+I*z∈slitPlane := by
  have H : ‖-I*z‖<1 := by simpa [norm_mul] using hz
  simpa only [neg_mul,sub_neg_eq_add] using HilbertBinomialPower.powF_slit _ H

theorem K_analytic (a : ℝ) (z : ℂ) (hz : ‖z‖<1) : AnalyticAt ℂ (K a) z := by
  unfold K
  exact ((analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (slit_minus z hz)).mul
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).cpow analyticAt_const (slit_plus z hz))

theorem K_derivative (a : ℝ) (z : ℂ) (hz : ‖z‖<1) :
    HasDerivAt (K a) ((2*(a:ℂ)-z)/(1+z^2)*K a z) z := by
  have Hm : 1-I*z≠0 := slitPlane_ne_zero (slit_minus z hz)
  have Hp : 1+I*z≠0 := slitPlane_ne_zero (slit_plus z hz)
  have U := (((hasDerivAt_id z).const_mul I).const_sub 1).cpow_const (c:=-v a) (slit_minus z hz)
  have V := (((hasDerivAt_id z).const_mul I).const_add 1).cpow_const (c:=-s a) (slit_plus z hz)
  have H := U.mul V
  convert H using 1
  unfold K
  have Em : (1-I*z)^(-v a-1)=(1-I*z)^(-v a)/(1-I*z) := by
    rw [show -v a-1=-v a+(-1:ℂ) by ring,cpow_add _ _ Hm,cpow_neg_one,div_eq_mul_inv]
  have Ep : (1+I*z)^(-s a-1)=(1+I*z)^(-s a)/(1+I*z) := by
    rw [show -s a-1=-s a+(-1:ℂ) by ring,cpow_add _ _ Hp,cpow_neg_one,div_eq_mul_inv]
  simp only [id_eq,Em,Ep]
  have E : 1+z^2=(1-I*z)*(1+I*z) := by ring_nf;rw [I_sq];ring
  have Hcalc : (2*(a:ℂ)-z)/(1+z^2)=(-v a)*(-I)/(1-I*z)+(-s a)*I/(1+I*z) := by
    rw [E]
    apply (div_eq_iff (mul_ne_zero Hm Hp)).2
    rw [add_mul]
    have hm : (-v a)*(-I)/(1-I*z)*((1-I*z)*(1+I*z))=(-v a)*(-I)*(1+I*z) := by
      rw [← mul_assoc,div_mul_cancel₀ _ Hm]
    have hp : (-s a)*I/(1+I*z)*((1-I*z)*(1+I*z))=(-s a)*I*(1-I*z) := by
      rw [mul_comm (1-I*z) (1+I*z),← mul_assoc,div_mul_cancel₀ _ Hp]
    rw [hm,hp]
    unfold v s
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [Hcalc]
  ring

theorem K_eq_real (a x : ℝ) (hx : |x|<1) : K a (x:ℂ)=(ReferenceGenerating.G a x:ℂ) := by
  let f := fun x : ℝ => K a (x:ℂ)/(ReferenceGenerating.G a x:ℂ)
  have Hder (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) : HasDerivAt f 0 x := by
    have hz : ‖(x:ℂ)‖<1 := by rw [norm_real,Real.norm_eq_abs];exact abs_lt.mpr hx
    have U := (K_derivative a (x:ℂ) hz).comp_ofReal
    have V := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (ReferenceGenerating.G_derivative a x)
    have V' : HasDerivAt (fun y : ℝ => (ReferenceGenerating.G a y:ℂ))
      (((2*a-x)/(1+x^2)*ReferenceGenerating.G a x:ℝ):ℂ) x := by simpa using V
    have H := U.div V' (ofReal_ne_zero.mpr (ReferenceGFIdentity.G_pos a x).ne')
    convert H using 1
    push_cast
    ring
  have EQ := isOpen_Ioo.eqOn_of_deriv_eq (f:=f) (g:=fun _ : ℝ => (1:ℂ))
    (s:=Ioo (-1:ℝ) 1) isPreconnected_Ioo
    (fun x hx => (Hder x hx).differentiableAt.differentiableWithinAt)
    (differentiableOn_const 1)
    (fun x hx => by rw [(Hder x hx).deriv,deriv_const])
    (show (0:ℝ)∈Ioo (-1:ℝ) 1 by norm_num) (by simp [f,K,ReferenceGenerating.G_zero])
  have E := EQ (abs_lt.mp hx)
  change K a (x:ℂ)/(ReferenceGenerating.G a x:ℂ)=1 at E
  simpa using (div_eq_iff (ofReal_ne_zero.mpr (ReferenceGFIdentity.G_pos a x).ne')).1 E

theorem p_generating_complex (a : ℝ) (z : ℂ) (hz : ‖z‖<1) :
    (∑' n : ℕ,(ReferencePollaczek.p a n:ℂ)*z^n)=K a z := by
  let F := (pseries a).sum
  have hF : AnalyticOnNhd ℂ F (Metric.ball 0 1) := by
    have hInside : Metric.ball (0:ℂ) 1⊆EMetric.ball 0 (pseries a).radius :=
      fun z hz=>pseries_inside a z (by simpa [Metric.mem_ball,dist_zero_right] using hz)
    have h0 : 0∈EMetric.ball (0:ℂ) (pseries a).radius := pseries_inside a 0 (by simp)
    have hr : 0<(pseries a).radius := by simpa using h0
    exact ((pseries a).hasFPowerSeriesOnBall hr).analyticOnNhd.mono hInside
  have hK : AnalyticOnNhd ℂ (K a) (Metric.ball 0 1) := by
    intro w hw
    exact K_analytic a w (by simpa [Metric.mem_ball,dist_zero_right] using hw)
  have hEq : ∃ᶠ z in 𝓝[≠] (0:ℂ),F z=K a z := by
    rw [frequently_iff_seq_forall]
    let y := fun n : ℕ => (1:ℝ)/((n:ℝ)+2)
    refine ⟨fun n => (y n:ℂ),?_,fun n=>?_⟩
    · rw [tendsto_nhdsWithin_iff]
      constructor
      · rw [← ofReal_zero,tendsto_ofReal_iff]
        have H := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
        simpa [y,one_div] using H
      · exact Eventually.of_forall (fun n=>by simp only [mem_compl_iff,mem_singleton_iff,ofReal_eq_zero,y];positivity)
    · have hy : 0<y n := by dsimp [y];positivity
      have hy1 : |y n|<1 := by rw [abs_of_pos hy];dsimp [y];apply (div_lt_one (by positivity)).2;linarith [Nat.cast_nonneg (α:=ℝ) n]
      have hyC : ‖(y n:ℂ)‖<1 := by simpa [norm_real,Real.norm_eq_abs] using hy1
      have H := (pseries_hassum a (y n) hyC).tsum_eq
      have Hr := ReferenceGFIdentity.generating_identity a (y n) hy1
      have HS := ofRealCLM.hasSum (p_poly_summable a (y n) hy1).hasSum
      have HE : (∑' n_1 : ℕ,(ReferencePollaczek.p a n_1:ℂ)*(y n:ℂ)^n_1)=(ReferenceSeries.S a (y n):ℂ) := by
        simpa [ReferenceSeries.S,← ofReal_mul,← ofReal_pow] using HS.tsum_eq
      change (pseries a).sum (y n:ℂ)=K a (y n:ℂ)
      rw [← H,HE,Hr,K_eq_real a _ hy1]
  exact (pseries_hassum a z hz).tsum_eq.trans
    (hF.eqOn_of_preconnected_of_frequently_eq hK ((convex_ball (0:ℂ) 1).isPreconnected) (by simp) hEq
      (by simpa [Metric.mem_ball,dist_zero_right] using hz : z∈Metric.ball 0 1))

#print axioms pseries_inside
#print axioms pseries_hassum
#print axioms K_derivative
#print axioms K_eq_real
#print axioms p_generating_complex
end HilbertPollaczekComplex
