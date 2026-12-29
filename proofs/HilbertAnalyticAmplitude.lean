import HilbertReflectedDecay
import HilbertSubtractedDecay
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
open Filter Set Complex
open scoped Topology
namespace HilbertAnalyticAmplitude
open HilbertReflectedPole HilbertReflectedDecay HilbertComplexWRegular HilbertSubtractedDecay
set_option maxHeartbeats 1000000

theorem Wc_analytic (a : ℝ) (z : ℂ) (hz : |z.im|<1/2) : AnalyticAt ℂ (Wc a) z := by
  unfold Wc
  have H : z^2+1/4≠0 := by
    rw [factor_quad]
    apply mul_ne_zero
    · intro E
      have H := congrArg Complex.im (sub_eq_zero.mp E)
      have HH : (I/2:ℂ).im=1/2 := by norm_num [Complex.div_im]
      rw [HH] at H
      linarith [(abs_lt.mp hz).2]
    · intro E
      have H := congrArg Complex.im E
      have HH : (I/2:ℂ).im=1/2 := by norm_num [Complex.div_im]
      rw [add_im,HH,zero_im] at H
      linarith [(abs_lt.mp hz).1]
  exact (V_analytic a z (by linarith)).div (by fun_prop) H

noncomputable def stripWidth (b : ℝ) : ℝ := if b=0 then 1/4 else min (1/4) (b/2)

theorem stripWidth_pos (b : ℝ) (hb : 0≤b) : 0<stripWidth b := by
  unfold stripWidth
  split
  · norm_num
  · rename_i h
    exact lt_min (by norm_num) (by have := lt_of_le_of_ne hb (Ne.symm h); positivity)

theorem stripWidth_le (b : ℝ) : stripWidth b≤1/4 := by
  unfold stripWidth
  split
  · rfl
  · exact min_le_left _ _

theorem reflected_strip_analytic (a b : ℝ) (hb : 0≤b) (z : ℂ)
    (hz : |z.im|<stripWidth b) : AnalyticAt ℂ (reflected a b) z := by
  have h1 := hz.trans_le (stripWidth_le b)
  have h2 := abs_lt.mp h1
  apply reflected_analytic_away a b z hb (by linarith) (by linarith)
  · by_cases h : b=0
    · exact Or.inl h
    · right
      have hB : stripWidth b≤b/2 := by simp [stripWidth,h,min_le_right]
      have H := abs_lt.mp hz
      linarith [lt_of_le_of_ne hb (Ne.symm h)]
  · intro E
    rw [E,I_im,abs_one] at h1
    norm_num at h1

theorem poly_exp_half (C : ℝ) (n : ℕ) (hC : 0<C) :
    ∃ R≥1,∀ x≥R, C*(1+x)^n*Real.exp (-Real.pi*x)≤Real.exp (-(Real.pi/2)*x) := by
  obtain ⟨S,hS,J⟩ := poly_exp_eventual (C*2^n) n
  refine ⟨2*S,by linarith,?_⟩
  intro x hx
  have hs : S≤x/2 := by linarith
  have hx0 : 0≤x := by linarith
  have hx' : 1+x≤2*(1+x/2) := by linarith
  have H := J (x/2) hs
  have H1 : C*(1+x)^n*Real.exp (-(Real.pi/2)*x)≤1 := by
    calc
      _ ≤ (C*2^n)*(1+x/2)^n*Real.exp (-(Real.pi/2)*x) := by
        rw [mul_assoc C (2^n),← mul_pow]
        gcongr
      _ = (C*2^n)*(1+x/2)^n*Real.exp (-Real.pi*(x/2)) := by congr 2 <;> ring
      _ ≤ 1/(1+(x/2)^2) := H
      _ ≤ 1 := by apply (div_le_iff₀ (by positivity)).2; nlinarith
  calc
    _ = (C*(1+x)^n*Real.exp (-(Real.pi/2)*x))*Real.exp (-(Real.pi/2)*x) := by
      rw [mul_assoc (C*(1+x)^n),← Real.exp_add];congr 2;ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right H1 (Real.exp_pos _).le

theorem compact_strip_exp (f : ℂ→ℂ) (r : ℝ) (hr : 0<r)
    (A : ∀ z, |z.im|≤r→AnalyticAt ℂ f z)
    (R : ℝ) (hR : 0<R) (H : ∀ z, R≤|z.re| → |z.im|≤r →
      ‖f z‖≤Real.exp (-(Real.pi/2)*|z.re|)) :
    ∃ C>0,∀ z,|z.im|≤r→‖f z‖≤C*Real.exp (-(Real.pi/2)*|z.re|) := by
  let S : Set ℂ := Icc (-R) R ×ℂ Icc (-r) r
  have HS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have HC : ContinuousOn f S := by
    intro z hz
    have hz' := mem_reProdIm.mp hz
    exact (A z (abs_le.mpr hz'.2)).continuousAt.continuousWithinAt
  obtain ⟨K,HK⟩ := HS.exists_bound_of_continuousOn HC
  let C := (1+|K|)*Real.exp ((Real.pi/2)*R)+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro z hz
  by_cases h : R≤|z.re|
  · exact (H z h hz).trans (by
      have J : 1≤C := by dsimp [C];nlinarith [show 0≤(1+|K|)*Real.exp ((Real.pi/2)*R) by positivity]
      simpa using mul_le_mul_of_nonneg_right J (Real.exp_pos _).le)
  · have h' : |z.re|≤R := le_of_not_ge h
    have hw : z∈S := mem_reProdIm.mpr ⟨abs_le.mp h',abs_le.mp hz⟩
    have H1 := HK z hw
    have H2 : 1≤Real.exp ((Real.pi/2)*R)*Real.exp (-(Real.pi/2)*|z.re|) := by
      rw [← Real.exp_add,Real.one_le_exp_iff]
      nlinarith [Real.pi_pos]
    calc
      _ ≤ 1+|K| := H1.trans ((le_abs_self _).trans (by linarith))
      _ ≤ (1+|K|)*(Real.exp ((Real.pi/2)*R)*Real.exp (-(Real.pi/2)*|z.re|)) := by
        simpa using mul_le_mul_of_nonneg_left H2 (by positivity : 0≤1+|K|)
      _ ≤ _ := by dsimp [C];nlinarith [Real.exp_pos (-(Real.pi/2)*|z.re|)]

theorem reflected_closed_strip (a b r : ℝ) (hb : 0≤b) (hr : 0<r) (hr' : r<stripWidth b) :
    ∃ C>0,∀ z, |z.im|≤r→‖reflected a b z‖≤C*Real.exp (-(Real.pi/2)*|z.re|) := by
  obtain ⟨R,hR,C,hC,n,H⟩ := reflected_exp_decay a b
  obtain ⟨S,hS,J⟩ := poly_exp_half C n hC
  apply compact_strip_exp _ r hr (fun z hz=>reflected_strip_analytic a b hb z (hz.trans_lt hr'))
    (max R S) (by linarith [le_max_left R S])
  intro z hz hz'
  exact (H z ((le_max_left _ _).trans hz) (by linarith [stripWidth_le b])).trans
    (J |z.re| ((le_max_right _ _).trans hz))

theorem Wc_closed_strip (a r : ℝ) (hr : 0<r) (hr' : r<1/2) :
    ∃ C>0,∀ z,|z.im|≤r→‖Wc a z‖≤C*Real.exp (-(Real.pi/2)*|z.re|) := by
  obtain ⟨R,hR,C,hC,H⟩ := Wc_exp_decay a
  obtain ⟨S,hS,J⟩ := poly_exp_half C 0 hC
  apply compact_strip_exp _ r hr (fun z hz=>Wc_analytic a z (hz.trans_lt hr'))
    (max R S) (by linarith [le_max_left R S])
  intro z hz hz'
  have K := J |z.re| ((le_max_right _ _).trans hz)
  simp only [pow_zero,mul_one] at K
  exact (H z ((le_max_left _ _).trans hz)).trans K

#print axioms Wc_closed_strip
#print axioms Wc_analytic
#print axioms reflected_strip_analytic
#print axioms poly_exp_half
#print axioms compact_strip_exp
#print axioms reflected_closed_strip
end HilbertAnalyticAmplitude
