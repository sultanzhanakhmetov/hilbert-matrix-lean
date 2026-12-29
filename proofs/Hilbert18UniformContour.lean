import Hilbert18ComplexJoint
import HilbertReflectedFourier
open Filter Set Complex MeasureTheory
open scoped Topology
namespace Hilbert18UniformContour
open Hilbert18ComplexJoint Hilbert18ComplexDecay HilbertComplexWRegular HilbertReflectedPole
open HilbertReflectedSubtract HilbertSubtractedDecay HilbertStripContour HilbertSubtractedStrip HilbertReflectedFourier
set_option maxHeartbeats 1500000

theorem residue_cont (b:ℝ) : Continuous (fun a:ℝ=>residue a b) := by
  have H : Continuous (fun a:ℝ=>V a I) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact (V_joint_continuousAt (a,I) (by norm_num)).comp (f:=fun a:ℝ=>(a,I)) (continuous_id.prodMk continuous_const).continuousAt
  unfold residue F
  exact (((continuous_const.mul H).mul continuous_const).div_const _).div_const _

theorem residue_uniform (A b:ℝ) :
    ∃ M≥0,∀ a∈Icc 0 A,‖residue a b‖≤M := by
  obtain ⟨M,HM⟩:=isCompact_Icc.exists_bound_of_continuousOn (residue_cont b).continuousOn (s:=Icc 0 A)
  exact ⟨max M 0,le_max_right _ _,fun a ha=>(HM a ha).trans (le_max_left _ _)⟩

theorem top_ne (x:ℝ) : point x (5/4)≠I ∧ point x (5/4)≠-I := by
  constructor <;> intro E <;> have J:=congrArg Complex.im E <;> norm_num [at_im] at J

theorem top_quad_ne (x:ℝ) : (point x (5/4))^2+1≠0 := by
  rw [show (point x (5/4))^2+1=(point x (5/4)-I)*(point x (5/4)+I) by ring_nf;rw [I_sq];ring]
  exact mul_ne_zero (sub_ne_zero.mpr (top_ne x).1) (by simpa [← eq_neg_iff_add_eq_zero] using (top_ne x).2)

theorem top_subtracted_cont (b:ℝ) (hb:0≤b) : Continuous (fun p:ℝ × ℝ=>subtracted p.1 b (point p.2 (5/4))) := by
  have Hmap : Continuous (fun p:ℝ × ℝ=>(p.1,point p.2 (5/4))) := by unfold point;fun_prop
  have HR : Continuous (fun p:ℝ × ℝ=>reflected p.1 b (point p.2 (5/4))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (reflected_joint_continuousAt b hb (p.1,point p.2 (5/4))
      (by norm_num [at_im]) (by norm_num [at_im])
      (Or.inr (by rw [at_im];linarith)) (top_ne p.2).1).comp (f:=fun p:ℝ × ℝ=>(p.1,point p.2 (5/4))) Hmap.continuousAt
  have HS : Continuous (fun p:ℝ × ℝ=>residue p.1 b*(2*I)/((point p.2 (5/4))^2+1)) := by
    apply Continuous.div
    · exact ((residue_cont b).comp continuous_fst).mul continuous_const
    · unfold point;fun_prop
    · intro p;exact top_quad_ne p.2
  have H := HR.sub HS
  convert H using 1
  funext p
  exact subtracted_eq p.1 b _ (top_ne p.2).1 (top_ne p.2).2

theorem top_subtracted_uniform (A b:ℝ) (hA:0≤A) (hb:0≤b) :
    ∃ C>0,∀ a∈Icc 0 A,∀ x:ℝ,‖subtracted a b (point x (5/4))‖≤C/(1+x^2) := by
  obtain ⟨M,hM,HM⟩:=residue_uniform A b
  obtain ⟨R,hR,C,hC,n,H⟩:=reflected_exp_decay_uniform A b hA
  obtain ⟨S,hS,J⟩:=poly_exp_eventual C n
  let D:=max R S
  have hD:2≤D:=hS.trans (le_max_right _ _)
  let Q:Set (ℝ × ℝ):=Icc 0 A ×ˢ Icc (-D) D
  have HQ:IsCompact Q:=isCompact_Icc.prod isCompact_Icc
  obtain ⟨K,HK⟩:=HQ.exists_bound_of_continuousOn (top_subtracted_cont b hb).continuousOn
  let B:=1+4*M+(1+|K|)*(1+D^2)
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro a ha x
  by_cases hx:D≤|x|
  · let z:=point x (5/4)
    have hzR:R≤|z.re|:=by dsimp [z];rw [at_re];exact (le_max_left _ _).trans hx
    have hzS:S≤|z.re|:=by dsimp [z];rw [at_re];exact (le_max_right _ _).trans hx
    have hz2:2≤|z.re|:=hS.trans hzS
    have H0:‖reflected a b z‖≤1/(1+x^2):=by
      have H1:|z.im|≤2:=by dsimp [z];norm_num [at_im]
      have E:=(H a ha z hzR H1).trans (J |z.re| hzS)
      simpa [z,at_re,sq_abs] using E
    have HT:=rational_decay z hz2
    change ‖subtracted a b z‖≤_
    rw [subtracted_eq a b z (top_ne x).1 (top_ne x).2]
    calc
      _ ≤ ‖reflected a b z‖+‖residue a b*(2*I)/(z^2+1)‖:=norm_sub_le _ _
      _ ≤ 1/(1+x^2)+M*(4/(1+x^2)):=by
        rw [mul_div_assoc,norm_mul]
        apply add_le_add H0
        exact mul_le_mul (HM a ha) (by simpa [z,at_re] using HT) (norm_nonneg _) hM
      _ = (1+4*M)/(1+x^2):=by ring
      _ ≤ _:=div_le_div_of_nonneg_right (by dsimp [B];nlinarith [show 0≤(1+|K|)*(1+D^2) by positivity]) (by positivity)
  · have hx':|x|≤D:=le_of_not_ge hx
    have hq:(a,x)∈Q:=⟨ha,abs_le.mp hx'⟩
    have hsq:x^2≤D^2:=by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg x) hx' 2
    apply (le_div_iff₀ (by positivity : 0<1+x^2)).2
    calc
      _ ≤ (1+|K|)*(1+D^2):=mul_le_mul ((HK (a,x) hq).trans ((le_abs_self _).trans (by linarith))) (by linarith) (by positivity) (by positivity)
      _ ≤ B:=by dsimp [B];linarith

#print axioms residue_cont
#print axioms residue_uniform
#print axioms top_ne
#print axioms top_quad_ne
#print axioms top_subtracted_cont
#print axioms top_subtracted_uniform
end Hilbert18UniformContour
