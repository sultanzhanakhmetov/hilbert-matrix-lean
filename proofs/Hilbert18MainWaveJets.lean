import Hilbert18UniformWaveAll
import Hilbert18WaveScale
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace Hilbert18MainWaveJets
open Hilbert18UniformWave Hilbert18UniformWaveAll Hilbert18WaveScale Hilbert18AmplitudeUniform
open HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertWaveDensity HilbertWaveFrequency
set_option maxHeartbeats 1500000

noncomputable def mainWave1 (α a L:ℝ) : ℝ :=
  if a=0 then if α=1/2 then 0 else G α
  else (2*B α a*((a:ℂ)*I)*phase L a).re

noncomputable def mainWave2 (α a L:ℝ) : ℝ := -a^2*mainWave α a L

theorem phase_L_hasDeriv (L a:ℝ) :
    HasDerivAt (fun t:ℝ=>phase t a) (((a:ℂ)*I)*phase L a) L := by
  have H : HasDerivAt (fun t:ℝ=>(a:ℂ)*(t:ℂ)*I) ((a:ℂ)*I) L := by
    simpa only [mul_one] using ((ofReal_hasDeriv L).const_mul (a:ℂ)).mul_const I
  simpa [phase,mul_comm (Complex.exp ((a:ℂ)*(L:ℂ)*I))] using H.cexp

theorem mainWave_hasDeriv (α a L:ℝ) : HasDerivAt (mainWave α a) (mainWave1 α a L) L := by
  by_cases ha:a=0
  · subst a
    by_cases hα:α=1/2
    · rw [show mainWave α 0 = fun _ : ℝ => 1/Real.sqrt Real.pi from by funext t;simp only [mainWave,if_true,if_pos hα]]
      simpa only [mainWave1,if_true,if_pos hα] using (hasDerivAt_const L (1/Real.sqrt Real.pi))
    · rw [show mainWave α 0 = fun t : ℝ => G α*(t+κ α) from by funext t;simp only [mainWave,if_true,if_neg hα]]
      simpa only [mainWave1,if_true,if_neg hα,id_eq,mul_one] using ((hasDerivAt_id L).add_const (κ α)).const_mul (G α)
  · rw [show mainWave α a=fun t:ℝ=>(2*B α a*phase t a).re from by funext t;simp [mainWave,ha]]
    simp only [mainWave1,if_neg ha]
    have H:HasDerivAt (fun t:ℝ=>2*B α a*phase t a) (2*B α a*((a:ℂ)*I)*phase L a) L := by
      convert (phase_L_hasDeriv L a).const_mul (2*B α a) using 1 <;> ring
    simpa [Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt L H

theorem mainWave1_hasDeriv (α a L:ℝ) : HasDerivAt (mainWave1 α a) (mainWave2 α a L) L := by
  by_cases ha:a=0
  · subst a
    rw [show mainWave1 α 0=fun _ : ℝ => (if α=1/2 then (0:ℝ) else G α) from by funext t;simp [mainWave1]]
    simpa [mainWave2] using (hasDerivAt_const L (if α=1/2 then (0:ℝ) else G α))
  · rw [show mainWave1 α a=fun t:ℝ=>(2*B α a*((a:ℂ)*I)*phase t a).re from by funext t;simp [mainWave1,ha]]
    simp only [mainWave2,mainWave,if_neg ha]
    have H:HasDerivAt (fun t:ℝ=>2*B α a*((a:ℂ)*I)*phase t a)
        ((((-a^2:ℝ):ℂ))*(2*B α a*phase L a)) L := by
      convert (phase_L_hasDeriv L a).const_mul (2*B α a*((a:ℂ)*I)) using 1
      push_cast
      ring_nf
      rw [I_sq]
      ring
    have J:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt L H
    simpa only [Function.comp_def,Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using J

theorem a_B_bound (α A:ℝ) (hα:1/2≤α) (hA:0<A) : ∃ C>0,∀ a∈Ioc 0 A, a*‖B α a‖≤C := by
  rcases eq_or_lt_of_le hα with h|h
  · rw [← h]
    obtain ⟨C,hC,HC⟩:=half_B_bound A
    exact ⟨A*C,by positivity,fun a ha=>mul_le_mul ha.2 (HC a ha) (norm_nonneg _) hA.le⟩
  · obtain ⟨K,hK,HK⟩:=B_pole_decomposition α A h
    refine ⟨1+K*A+|G α/2|,by positivity,?_⟩
    intro a ha
    have H:=HK a ha
    have J:=norm_add_le (B α a-((G α/2:ℝ):ℂ)/((a:ℂ)*I)) (((G α/2:ℝ):ℂ)/((a:ℂ)*I))
    rw [sub_add_cancel,norm_div,norm_mul,norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ha.1] at J
    have HB:=mul_le_mul_of_nonneg_left (J.trans (add_le_add_right H _)) ha.1.le
    calc
      _ ≤ K*a+|G α/2|:=HB.trans_eq (by field_simp [ha.1.ne'] <;> ring)
      _ ≤ _:=by linarith [mul_le_mul_of_nonneg_left ha.2 hK.le]

theorem wave_jets_uniform (α A:ℝ) (hα:1/2≤α) (hA:0<A) :
    ∃ C>0,∀ a∈Icc 0 A,∀ L≥0,
      |mainWave α a L|≤C*waveScale α a L ∧ |mainWave1 α a L|≤C ∧ |mainWave2 α a L|≤C := by
  obtain ⟨C,hC,HC⟩:=mainWave_bound α A hα
  obtain ⟨D,hD,HD⟩:=a_B_bound α A hα hA
  let K:=1+C+2*D+2*A*D+|G α|
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro a ha L hL
  refine ⟨(HC a ha L hL).trans (mul_le_mul_of_nonneg_right (by dsimp [K];nlinarith [mul_nonneg hA.le hD.le,abs_nonneg (G α)]) ((by norm_num : (0:ℝ)≤1).trans (waveScale_ge_one α a L ha.1 hL))),?_,?_⟩
  · by_cases hz:a=0
    · subst a
      simp only [mainWave1,if_true]
      split
      · simp;dsimp [K];positivity
      · dsimp [K];nlinarith [mul_nonneg hA.le hD.le]
    · have ha0:0<a:=lt_of_le_of_ne ha.1 (Ne.symm hz)
      simp only [mainWave1,if_neg hz]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,norm_mul,norm_mul,norm_mul,norm_I,mul_one,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha0]
      norm_num
      have H:=HD a ⟨ha0,ha.2⟩
      dsimp [K]
      nlinarith [mul_nonneg hA.le hD.le,abs_nonneg (G α),show 2*(a*‖B α a‖)≤2*D by linarith]
  · by_cases hz:a=0
    · subst a
      simp [mainWave2]
      dsimp [K];positivity
    · have ha0:0<a:=lt_of_le_of_ne ha.1 (Ne.symm hz)
      simp only [mainWave2,mainWave,if_neg hz,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a)]
      have H:=HD a ⟨ha0,ha.2⟩
      have J:|(2*B α a*phase L a).re|≤2*‖B α a‖:=(Complex.abs_re_le_norm _).trans (by rw [norm_mul,norm_mul,phase_norm,mul_one];norm_num)
      calc
        _ ≤ a^2*(2*‖B α a‖):=mul_le_mul_of_nonneg_left J (sq_nonneg _)
        _ = 2*a*(a*‖B α a‖):=by ring
        _ ≤ 2*A*D:=mul_le_mul (by linarith [ha.2]) H (by positivity) (by positivity)
        _ ≤ _:=by dsimp [K];linarith [abs_nonneg (G α)]

#print axioms phase_L_hasDeriv
#print axioms mainWave_hasDeriv
#print axioms mainWave1_hasDeriv
#print axioms a_B_bound
#print axioms wave_jets_uniform
end Hilbert18MainWaveJets
