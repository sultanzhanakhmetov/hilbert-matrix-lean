import HilbertCriticalWReal
import HilbertWaveEntryIntegral
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalEntryIntegral
open HilbertWaveEntryPointwise HilbertWaveKernelAlgebra HilbertActualWaveError HilbertWReal HilbertReflectedPole HilbertCutErrorBound HilbertFrequencyCutoff HilbertWaveErrorProduct HilbertAmplitudeDerivatives HilbertEvenExtension HilbertWaveEntryIntegral HilbertCriticalWReal HilbertWaveDensity
set_option maxHeartbeats 1500000
theorem pointwise_expansion_crit (α : ℝ)  (hα : 1/2≤α) :
    ∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,∀ x:ℝ,0<x→
      entryNorm 0 α n j l x =
      (directTerm 0 α n j l x+conj (directTerm 0 α n j l x)+
       reflTerm 0 α n j l x+conj (reflTerm 0 α n j l x))/(2*(Real.pi:ℂ)) := by
  obtain ⟨C,hC,H⟩:=HilbertWaveLemma.wave_lemma α hα
  obtain ⟨J,HJ⟩:=eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℕ)] with n hnJ hn j hj l hl x hx
  have hXj : (n:ℝ)≤X α j := by
    have H0 : (n:ℝ)≤j := by exact_mod_cast hj
    unfold X;linarith
  have hXl : (n:ℝ)≤X α l := by
    have H0 : (n:ℝ)≤l := by exact_mod_cast hl
    unfold X;linarith
  have hJ := HJ j (hnJ.trans hj)
  have hL := HJ l (hnJ.trans hl)
  by_cases Hwin : x≤2*(n:ℝ)^(1/8:ℝ)
  · have hwj : x≤2*(HilbertWaveLemma.X α j)^(1/8:ℝ) := by
      change x≤2*(X α j)^(1/8:ℝ)
      exact Hwin.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hXj (by norm_num)) (by norm_num))
    have hwl : x≤2*(HilbertWaveLemma.X α l)^(1/8:ℝ) := by
      change x≤2*(X α l)^(1/8:ℝ)
      exact Hwin.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg n) hXl (by norm_num)) (by norm_num))
    unfold entryNorm
    rw [q_scaled α j x hα (hJ.2.2 x hx hwj),q_scaled α l x hα (hL.2.2 x hx hwl)]
    rw [weighted_expand α x _ _ _ _ (by linarith) hx.ne']
    have Hconj : conj (E α l false x)=E α l true x := by rw [E_true,E_false,hL.2.1]
    rw [Hconj]
    have HR := reflected_eq 0 (α-1/2) (x:ℂ) (by simpa using hx.ne')
    have HK : conj (keepC n x)=keepC n x := by simp [keepC]
    unfold directTerm reflTerm
    rw [HR]
    simp only [map_mul,map_add,map_one,HK,Wc_conj_crit x]
    ring
  · have Hk : keepC n x=0 := by
      unfold keepC
      rw [keep_high n hn x (by rw [abs_of_pos hx];exact (le_of_not_ge Hwin))]
      simp
    simp [entryNorm,directTerm,reflTerm,Hk]


theorem direct_symm_crit (α : ℝ) (n j l : ℕ) (x : ℝ) 
    (hj : 2≤X α j) (hl : 2≤X α l) :
    directTerm 0 α n j l (-x)=conj (directTerm 0 α n j l x) := by
  unfold directTerm
  rw [E_symm _ _ _ _ hj,E_symm _ _ _ _ hl,keepC_even,Wc_even_crit x]
  have HP : HilbertWaveFrequency.phase (Real.log (X α j)-Real.log (X α l)) (-x)=
      conj (HilbertWaveFrequency.phase (Real.log (X α j)-Real.log (X α l)) x) := by
    rw [phase_conj]
    unfold HilbertWaveFrequency.phase
    push_cast
    congr 1
    ring
  rw [HP]
  simp [map_mul,map_add,keepC_conj,Wc_conj_crit x]


theorem refl_symm_crit (α : ℝ) (n j l : ℕ) (x : ℝ)  (hα : 1/2≤α)
    (hj : 2≤X α j) (hl : 2≤X α l) :
    reflTerm 0 α n j l (-x)=conj (reflTerm 0 α n j l x) := by
  unfold reflTerm
  rw [E_symm _ _ _ _ hj,E_symm _ _ _ _ hl,keepC_even,reflected_conj_crit α x hα]
  have HP : HilbertWaveFrequency.phase (Real.log (X α j)+Real.log (X α l)) (-x)=
      conj (HilbertWaveFrequency.phase (Real.log (X α j)+Real.log (X α l)) x) := by
    rw [phase_conj]
    unfold HilbertWaveFrequency.phase
    push_cast
    congr 1
    ring
  rw [HP]
  simp [map_mul,map_add,keepC_conj]


theorem entry_integral_crit (α : ℝ)  (hα : 1/2≤α) :
    ∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,
      (∫ x in Ioi (0:ℝ),entryNorm 0 α n j l x)=
      ((∫ x:ℝ,directTerm 0 α n j l x)+(∫ x:ℝ,reflTerm 0 α n j l x))/(2*(Real.pi:ℂ)) := by
  obtain ⟨C,hC,H⟩:=local_bounds α hα
  filter_upwards [pointwise_expansion_crit α hα,H,eventually_ge_atTop (2:ℕ)] with n Hn HB hn j hj l hl
  have hJ : 2≤X α j := by
    have H : (2:ℝ)≤j := by exact_mod_cast hn.trans hj
    unfold X;linarith
  have hL : 2≤X α l := by
    have H : (2:ℝ)≤l := by exact_mod_cast hn.trans hl
    unfold X;linarith
  have HD : Integrable (directTerm 0 α n j l) :=
    generalTerm_integrable n (by omega) _ _ _ _ ((Wc_smooth 0).of_le (by simp))
      (fun x hx=>(HB j hj false x hx).1) (fun x hx=>(HB l hl true x hx).1)
  have HR : Integrable (reflTerm 0 α n j l) :=
    generalTerm_integrable n (by omega) _ _ _ _ ((reflected_smooth 0 (α-1/2) (by linarith)).of_le (by simp))
      (fun x hx=>(HB j hj false x hx).1) (fun x hx=>(HB l hl false x hx).1)
  have HD' : Integrable (fun x=>directTerm 0 α n j l x+conj (directTerm 0 α n j l x)) :=
    HD.add ((Complex.conjCLE.toContinuousLinearMap).integrable_comp HD)
  have HR' : Integrable (fun x=>reflTerm 0 α n j l x+conj (reflTerm 0 α n j l x)) :=
    HR.add ((Complex.conjCLE.toContinuousLinearMap).integrable_comp HR)
  calc
    _ = ∫ x in Ioi (0:ℝ),(directTerm 0 α n j l x+conj (directTerm 0 α n j l x)+
      (reflTerm 0 α n j l x+conj (reflTerm 0 α n j l x)))/(2*(Real.pi:ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      rw [Hn j hj l hl x hx]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [integral_mul_const,integral_add HD'.integrableOn HR'.integrableOn]
      have E1 := halfline_extension _ HD (ae_of_all _ (fun x=>direct_symm_crit α n j l x hJ hL))
      have E2 := halfline_extension _ HR (ae_of_all _ (fun x=>refl_symm_crit α n j l x hα hJ hL))
      rw [← E1,← E2]

#print axioms pointwise_expansion_crit
#print axioms direct_symm_crit
#print axioms refl_symm_crit
#print axioms entry_integral_crit
end HilbertCriticalEntryIntegral
