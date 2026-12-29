import Hilbert18ComplexDecay
import HilbertAnalyticAmplitude
open Filter Set Complex
open scoped Topology
namespace Hilbert18ComplexJoint
open Hilbert18ComplexDecay HilbertReflectedPole HilbertComplexWRegular HilbertWFlat
open HilbertReflectedGammaRegular HilbertAnalyticAmplitude
set_option maxHeartbeats 1500000

theorem V_joint_continuousAt (p:ℝ × ℂ) (hp:|p.2.im|<2) :
    ContinuousAt (fun q:ℝ × ℂ=>V q.1 q.2) p := by
  have hc : Continuous sdC := continuous_iff_continuousAt.mpr (fun z=>(sdC_analytic z).continuousAt)
  have H1 : Continuous (fun q:ℝ × ℂ=>sdC (q.2+(q.1:ℂ))) := hc.comp (by fun_prop)
  have H2 : Continuous (fun q:ℝ × ℂ=>sdC (q.2-(q.1:ℂ))) := hc.comp (by fun_prop)
  have HB : Continuous (fun q:ℝ × ℂ=>(beta q.1:ℂ)) := by unfold beta;fun_prop
  have h1:=sdC_ne_zero (p.2+(p.1:ℂ)) (by simpa using hp)
  have h2:=sdC_ne_zero (p.2-(p.1:ℂ)) (by simpa using hp)
  unfold V
  exact HB.continuousAt.div ((continuousAt_const.mul H1.continuousAt).mul H2.continuousAt) (mul_ne_zero (mul_ne_zero (by norm_num) h1) h2)

theorem Wc_joint_continuousAt (p:ℝ × ℂ) (hp:|p.2.im|<1/2) :
    ContinuousAt (fun q:ℝ × ℂ=>Wc q.1 q.2) p := by
  have H : p.2^2+1/4≠0 := by
    rw [factor_quad]
    have HH : (I/2:ℂ).im=1/2:=by norm_num [Complex.div_im]
    apply mul_ne_zero
    · intro E
      have J:=congrArg Complex.im (sub_eq_zero.mp E)
      rw [HH] at J
      linarith [(abs_lt.mp hp).2]
    · intro E
      have J:=congrArg Complex.im E
      rw [add_im,HH,zero_im] at J
      linarith [(abs_lt.mp hp).1]
  unfold Wc
  exact (V_joint_continuousAt p (by linarith)).div (by fun_prop) H

theorem reflected_joint_continuousAt (b:ℝ) (hb:0≤b) (p:ℝ × ℂ)
    (h0:-1/2<p.2.im) (h1:p.2.im<3/2) (hbz:b=0 ∨ 0<b+p.2.im)
    (hi:p.2≠I) : ContinuousAt (fun q:ℝ × ℂ=>reflected q.1 b q.2) p := by
  have hp:|p.2.im|<2:=abs_lt.mpr ⟨by linarith,by linarith⟩
  have hplus:p.2+I/2≠0:=by
    intro E
    have J:=congrArg Complex.im E
    rw [add_im,show (I/2:ℂ).im=1/2 by norm_num [Complex.div_im],zero_im] at J
    linarith
  have htwo:2+2*I*p.2≠0:=by
    intro E
    have J:=congrArg (fun w:ℂ=>w*I) E
    change (2+2*I*p.2)*I=0*I at J
    simp only [zero_mul] at J
    have E':(2+2*I*p.2)*I=2*I-2*p.2:=by ring_nf;rw [I_sq];ring
    rw [E'] at J
    apply hi
    apply Complex.ext
    · have H:=congrArg Complex.re J
      simp at H
      simp [I_re]; linarith
    · have H:=congrArg Complex.im J
      simp at H
      simp [I_im]; linarith
  have HR : ContinuousAt (fun q:ℝ × ℂ=>regular b q.2) p :=
    (regular_analytic b p.2 hb h0 h1 hbz).continuousAt.comp continuous_snd.continuousAt
  unfold reflected F
  exact (((continuousAt_const.mul (V_joint_continuousAt p hp)).mul HR).div (by fun_prop) hplus).div (by fun_prop) htwo

theorem reflected_joint_strip (b:ℝ) (hb:0≤b) (p:ℝ × ℂ) (hp:|p.2.im|<stripWidth b) :
    ContinuousAt (fun q:ℝ × ℂ=>reflected q.1 b q.2) p := by
  have h1:=hp.trans_le (stripWidth_le b)
  have h2:=abs_lt.mp h1
  apply reflected_joint_continuousAt b hb p (by linarith) (by linarith)
  · by_cases h:b=0
    · exact Or.inl h
    · right
      have H:stripWidth b≤b/2:=by simp [stripWidth,h,min_le_right]
      linarith [lt_of_le_of_ne hb (Ne.symm h),(abs_lt.mp hp).1]
  · intro E
    rw [E,I_im,abs_one] at h1
    norm_num at h1

theorem compact_strip_uniform (A:ℝ) (f:ℝ→ℂ→ℂ) (r R:ℝ) (hR:0<R)
    (HC:∀ p:ℝ × ℂ, p.1∈Icc 0 A→|p.2.im|≤r→ContinuousAt (fun q:ℝ × ℂ=>f q.1 q.2) p)
    (HT:∀ a∈Icc 0 A,∀ z:ℂ,R≤|z.re|→|z.im|≤r→‖f a z‖≤Real.exp (-(Real.pi/2)*|z.re|)) :
    ∃ C>0,∀ a∈Icc 0 A,∀ z:ℂ,|z.im|≤r→‖f a z‖≤C*Real.exp (-(Real.pi/2)*|z.re|) := by
  let S : Set (ℝ × ℂ):= Icc 0 A ×ˢ (Icc (-R) R ×ℂ Icc (-r) r)
  have HS:IsCompact S:=isCompact_Icc.prod (isCompact_Icc.reProdIm isCompact_Icc)
  have HCS:ContinuousOn (fun q:ℝ × ℂ=>f q.1 q.2) S := by
    intro p hp
    exact (HC p hp.1 (abs_le.mpr (mem_reProdIm.mp hp.2).2)).continuousWithinAt
  obtain ⟨K,HK⟩ := HS.exists_bound_of_continuousOn HCS
  let C := (1+|K|)*Real.exp ((Real.pi/2)*R)+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro a ha z hz
  by_cases h:R≤|z.re|
  · exact (HT a ha z h hz).trans (by
      have J:1≤C:=by dsimp [C];nlinarith [show 0≤(1+|K|)*Real.exp ((Real.pi/2)*R) by positivity]
      simpa using mul_le_mul_of_nonneg_right J (Real.exp_pos _).le)
  · have h':|z.re|≤R:=le_of_not_ge h
    have hw:(a,z)∈S:=⟨ha,mem_reProdIm.mpr ⟨abs_le.mp h',abs_le.mp hz⟩⟩
    have H1:=HK (a,z) hw
    have H2:1≤Real.exp ((Real.pi/2)*R)*Real.exp (-(Real.pi/2)*|z.re|):=by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      nlinarith [Real.pi_pos]
    calc
      _ ≤ 1+|K| := H1.trans ((le_abs_self _).trans (by linarith))
      _ ≤ (1+|K|)*(Real.exp ((Real.pi/2)*R)*Real.exp (-(Real.pi/2)*|z.re|)) := by
        simpa using mul_le_mul_of_nonneg_left H2 (by positivity : 0≤1+|K|)
      _ ≤ _ := by dsimp [C];nlinarith [Real.exp_pos (-(Real.pi/2)*|z.re|)]

theorem Wc_closed_strip_uniform (A r:ℝ) (hA:0≤A) (hr:0<r) (hr':r<1/2) :
    ∃ C>0,∀ a∈Icc 0 A,∀ z,|z.im|≤r→‖Wc a z‖≤C*Real.exp (-(Real.pi/2)*|z.re|) := by
  obtain ⟨R,hR,C,hC,H⟩:=Wc_exp_decay_uniform A hA
  obtain ⟨S,hS,J⟩:=poly_exp_half C 0 hC
  apply compact_strip_uniform A Wc r (max R S) (by linarith [le_max_left R S])
    (fun p _ hp=>Wc_joint_continuousAt p (hp.trans_lt hr'))
  intro a ha z hz hz'
  have K:=J |z.re| ((le_max_right _ _).trans hz)
  simp only [pow_zero,mul_one] at K
  exact (H a ha z ((le_max_left _ _).trans hz)).trans K

theorem reflected_closed_strip_uniform (A b r:ℝ) (hA:0≤A) (hb:0≤b) (hr:0<r) (hr':r<stripWidth b) :
    ∃ C>0,∀ a∈Icc 0 A,∀ z,|z.im|≤r→‖reflected a b z‖≤C*Real.exp (-(Real.pi/2)*|z.re|) := by
  obtain ⟨R,hR,C,hC,n,H⟩:=reflected_exp_decay_uniform A b hA
  obtain ⟨S,hS,J⟩:=poly_exp_half C n hC
  apply compact_strip_uniform A (fun a=>reflected a b) r (max R S) (by linarith [le_max_left R S])
    (fun p _ hp=>reflected_joint_strip b hb p (hp.trans_lt hr'))
  intro a ha z hz hz'
  exact (H a ha z ((le_max_left _ _).trans hz) (by linarith [stripWidth_le b])).trans
    (J |z.re| ((le_max_right _ _).trans hz))

#print axioms V_joint_continuousAt
#print axioms Wc_joint_continuousAt
#print axioms reflected_joint_continuousAt
#print axioms reflected_joint_strip
#print axioms compact_strip_uniform
#print axioms Wc_closed_strip_uniform
#print axioms reflected_closed_strip_uniform
end Hilbert18ComplexJoint
