import HilbertHalflineExpChange
import HilbertExpUnclipL2
import HilbertClippedExpInverse
open Filter Set MeasureTheory
open scoped Topology ENNReal InnerProductSpace
namespace HilbertHalflineExpInverse
open HilbertHalflineExpChange HilbertExpUnclipL2 HilbertClippedExpInverse HilbertExpClipMultiplication
  HilbertReciprocalCoercivity CoerciveCompression
set_option maxHeartbeats 1500000

theorem W_norm_le (δ L : ℝ) (hδ : 0≤δ) (hL : 0≤L) (x : H)
    (hw : MemLp (fun t=>Real.exp (δ*max 0 t)*x t) 2 volume) :
    ‖W δ L hδ hL x‖≤‖hw.toLp (fun t=>Real.exp (δ*max 0 t)*x t)‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [W_ae δ L hδ hL x,hw.coeFn_toLp] with t h1 h2
  rw [h1,h2]
  simp only [Real.norm_eq_abs,abs_mul,weight,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_right _ _) hδ)) (abs_nonneg _)

theorem exp_inverse (a α η : ℝ) (ha : 0<a) (hα : 1/2≤α) (hη : 0<η) :
    ∃ δ>0,δ<η ∧ δ≤1/8 ∧ ∀ u:H,
      MemLp (fun t=>Real.exp (δ*max 0 t)*u t) 2 volume →
      MemLp (fun t=>Real.exp (δ*max 0 t)*(Ring.inverse (Khalf a α hα) u) t) 2 volume := by
  obtain ⟨c,hc,hc1,Htail,Hhalf⟩:=common_coercivity a α ha hα
  obtain ⟨M,hM,HM⟩:=change_norm a α ha hα
  let δ:=min (η/2) (min (1/8) (c/(2*M)))
  have hd : 0<δ := by dsimp [δ];positivity
  have hη' : δ<η := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hd1 : δ≤1/8 := (min_le_right _ _).trans (min_le_left _ _)
  have hd2 : δ≤c/(2*M) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hη',hd1,?_⟩
  intro u hu
  let K:=Khalf a α hα
  let V:=Ring.inverse K
  let z:=V u
  have hK : IsUnit K := coercive_unit K c hc Hhalf
  have hV : ‖V‖≤c⁻¹ := inverse_bound K c hc Hhalf
  have hz : K z=u := by
    have H := congrArg (fun T:H→L[ℝ] H=>T u) (Ring.mul_inverse_cancel K hK)
    exact H
  apply unclip_mem δ hd.le z (2*c⁻¹*‖hu.toLp (fun t=>Real.exp (δ*max 0 t)*u t)‖) (by positivity)
  intro L hL
  have Hsmall : ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤1/(2*c⁻¹) := by
    have H := HM δ ⟨hd.le,hd1⟩ L hL
    change ‖W δ L hd.le hL*K*J δ L hd.le hL-K‖≤M*δ at H
    refine H.trans ?_
    have h := (mul_le_mul_of_nonneg_left hd2 hM.le)
    have E : M*(c/(2*M))=1/(2*c⁻¹) := by field_simp [hM.ne',hc.ne']
    exact h.trans_eq E
  have H := clipped_solution K V (W δ L hd.le hL) (J δ L hd.le hL) c⁻¹ (by positivity)
    (Ring.inverse_mul_cancel K hK) (JW δ L hd.le hL) hV Hsmall z u hz
  exact H.trans (mul_le_mul_of_nonneg_left (W_norm_le δ L hd.le hL u hu) (by positivity))

#print axioms exp_inverse
end HilbertHalflineExpInverse
