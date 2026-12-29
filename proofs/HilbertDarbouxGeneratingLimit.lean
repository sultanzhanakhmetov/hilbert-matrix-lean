import HilbertQGeneratingGlobal
import HilbertEulerConnection
import HilbertCenteredBinomial
import HilbertAbelPhaseUniqueness
open Filter Set Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace HilbertDarbouxGeneratingLimit
open HilbertQGeneratingGlobal HilbertEulerConnection HilbertCenteredBinomial HilbertAbelPhaseUniqueness HilbertBetaMoments
set_option maxHeartbeats 1000000

noncomputable def u (α a : ℝ) : ℂ := ((α-1/2:ℝ):ℂ)+(a:ℂ)*I
noncomputable def v (a : ℝ) : ℂ := s (-a)
noncomputable def ampPlus (α a : ℝ) := B (v a) (s a)/betaIntegral (u α a) (v a)
noncomputable def ampMinus (α a : ℝ) := A (u α a) (v a) (s a)/betaIntegral (u α a) (v a)
noncomputable def normalized (α a ε : ℝ) : ℂ :=
  (Real.sqrt ε:ℂ)*(∑' n : ℕ,(DualHahnCore.q α (a^2) n:ℂ)*((1-ε:ℝ):ℂ)^n)

theorem u_re (α a : ℝ) : (u α a).re=α-1/2 := by simp [u]
theorem u_v (α a : ℝ) : u α a+v a=(α:ℂ) := by unfold u v s;push_cast;ring
theorem v_s (a : ℝ) : v a-s a= -2*(a:ℂ)*I := by unfold v s;push_cast;ring
theorem v_ne_s (a : ℝ) (ha : 0<a) : v a-s a≠0 := by
  rw [v_s]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr ha.ne')) I_ne_zero
theorem square_root_factor (a ε : ℝ) (he : 0<ε) :
    (Real.sqrt ε:ℂ)*(ε:ℂ)^(-v a)=p a ε := by
  rw [Real.sqrt_eq_rpow,ofReal_cpow he.le]
  rw [← cpow_add _ _ (ofReal_ne_zero.mpr he.ne')]
  unfold p v s
  push_cast
  congr 1
  ring

theorem normalized_integral (α a ε : ℝ) (hα : 1/2<α) (ha : 0<a)
    (he : 0<ε) (he1 : ε<1) :
    normalized α a ε=p a ε*
      ((∫ r in Ioo (0:ℝ) 1,fullEuler (u α a) (v a) (s a) ε r)/betaIntegral (u α a) (v a)) := by
  have hu : 0<(u α a).re := by rw [u_re];linarith
  have hv : 0<(v a).re := by rw [v,s_re];norm_num
  have hs : 0<(s a).re := by rw [s_re];norm_num
  have hβ := HilbertPfaff.beta_ne_zero (u α a) (v a) hu hv
  have hz : ‖((1-ε:ℝ):ℂ)‖<1 := by rw [norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0<1-ε)];linarith
  have H := hypergeom_flip (u α a) (v a) (s a) hu hv hs ε he he1
  rw [u_v] at H
  unfold normalized
  rw [q_generating_global α a hα ha _ hz]
  push_cast
  rw [sub_sub_cancel]
  have E : (-1/2+(a:ℂ)*I)=-v a := by unfold v s;push_cast;ring
  rw [E,← mul_assoc,square_root_factor a ε he]
  rw [← H]
  congr 1
  field_simp [hβ]
  unfold s u
  push_cast
  congr 1 <;> ring

theorem normalized_known_expansion (α a : ℝ) (hα : 1/2<α) (ha : 0<a) :
    Tendsto (fun ε : ℝ => normalized α a ε-
      (ampPlus α a*p (-a) ε+ampMinus α a*p a ε)) (𝓝[>] 0) (𝓝 0) := by
  have hu : 0<(u α a).re := by rw [u_re];linarith
  have hv : 0<(v a).re := by rw [v,s_re];norm_num
  have hs : 0<(s a).re := by rw [s_re];norm_num
  have hβ := HilbertPfaff.beta_ne_zero (u α a) (v a) hu hv
  have hd : (v a-s a).re=0 := by rw [v_s];simp
  have H := euler_connection_limit (u α a) (v a) (s a) hu hv hs.le hd (v_ne_s a ha)
  have HD := H.div_const (betaIntegral (u α a) (v a))
  simp only [zero_div] at HD
  have HN := HD.norm
  simp only [norm_zero] at HN
  apply squeeze_zero_norm' _ HN
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε he he1
  have hp : p a ε*(ε:ℂ)^(v a-s a)=p (-a) ε := by
    unfold p
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr he.ne')]
    congr 1
    rw [v_s]
    push_cast
    ring
  have E : normalized α a ε-(ampPlus α a*p (-a) ε+ampMinus α a*p a ε)=
    p a ε*(((∫ r in Ioo (0:ℝ) 1,fullEuler (u α a) (v a) (s a) ε r)-
      (A (u α a) (v a) (s a)+B (v a) (s a)*(ε:ℂ)^(v a-s a)))/betaIntegral (u α a) (v a)) := by
    rw [normalized_integral α a ε hα ha he he1]
    unfold ampPlus ampMinus
    rw [← hp]
    ring
  rw [E,norm_mul,p_norm a ε he,one_mul]

#print axioms normalized_integral
#print axioms normalized_known_expansion
end HilbertDarbouxGeneratingLimit
