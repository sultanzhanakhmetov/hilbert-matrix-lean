import HilbertCriticalEntryIntegral
import HilbertCriticalRetained
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18EntryUniform
open HilbertWaveEntryPointwise HilbertWaveKernelAlgebra HilbertActualWaveError HilbertWReal HilbertReflectedPole HilbertCutErrorBound HilbertFrequencyCutoff HilbertWaveErrorProduct HilbertAmplitudeDerivatives HilbertEvenExtension HilbertWaveEntryIntegral HilbertCriticalWReal HilbertWaveDensity HilbertCriticalEntryIntegral HilbertCriticalRetained HilbertRetainedOperatorEntry HilbertRetainedTail GreenSmoothFunctional HilbertWOmittedBound HilbertWOmittedScale HilbertWFlat
set_option maxHeartbeats 1500000

theorem Wc_conj_nonneg (a x:ℝ) (ha:0≤a) : conj (Wc a (x:ℂ))=Wc a (x:ℂ) := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact Wc_conj_crit x
  · exact Wc_conj a x h
theorem pointwise_expansion_uniform (α : ℝ) (hα : 1/2≤α) :
    ∀ᶠ n : ℕ in atTop,∀ a≥0,∀ j≥n,∀ l≥n,∀ x:ℝ,0<x→
      entryNorm a α n j l x =
      (directTerm a α n j l x+conj (directTerm a α n j l x)+
       reflTerm a α n j l x+conj (reflTerm a α n j l x))/(2*(Real.pi:ℂ)) := by
  obtain ⟨C,hC,H⟩:=HilbertWaveLemma.wave_lemma α hα
  obtain ⟨J,HJ⟩:=eventually_atTop.mp H
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℕ)] with n hnJ hn a ha j hj l hl x hx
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
    have HR := reflected_eq a (α-1/2) (x:ℂ) (by simpa using hx.ne')
    have HK : conj (keepC n x)=keepC n x := by simp [keepC]
    unfold directTerm reflTerm
    rw [HR]
    simp only [map_mul,map_add,map_one,HK,Wc_conj_nonneg a x ha]
    ring
  · have Hk : keepC n x=0 := by
      unfold keepC
      rw [keep_high n hn x (by rw [abs_of_pos hx];exact (le_of_not_ge Hwin))]
      simp
    simp [entryNorm,directTerm,reflTerm,Hk]

theorem entry_integral_uniform (α : ℝ) (hα : 1/2≤α) :
    ∀ᶠ n : ℕ in atTop,∀ a≥0,∀ j≥n,∀ l≥n,
      (∫ x in Ioi (0:ℝ),entryNorm a α n j l x)=
      ((∫ x:ℝ,directTerm a α n j l x)+(∫ x:ℝ,reflTerm a α n j l x))/(2*(Real.pi:ℂ)) := by
  obtain ⟨C,hC,H⟩:=local_bounds α hα
  filter_upwards [pointwise_expansion_uniform α hα,H,eventually_ge_atTop (2:ℕ)] with n Hn HB hn a ha j hj l hl
  have hJ : 2≤X α j := by
    have H : (2:ℝ)≤j := by exact_mod_cast hn.trans hj
    unfold X;linarith
  have hL : 2≤X α l := by
    have H : (2:ℝ)≤l := by exact_mod_cast hn.trans hl
    unfold X;linarith
  have HD : Integrable (directTerm a α n j l) :=
    generalTerm_integrable n (by omega) _ _ _ _ ((Wc_smooth a).of_le (by simp))
      (fun x hx=>(HB j hj false x hx).1) (fun x hx=>(HB l hl true x hx).1)
  have HR : Integrable (reflTerm a α n j l) :=
    generalTerm_integrable n (by omega) _ _ _ _ ((reflected_smooth a (α-1/2) (by linarith)).of_le (by simp))
      (fun x hx=>(HB j hj false x hx).1) (fun x hx=>(HB l hl false x hx).1)
  have HD' : Integrable (fun x=>directTerm a α n j l x+conj (directTerm a α n j l x)) :=
    HD.add ((Complex.conjCLE.toContinuousLinearMap).integrable_comp HD)
  have HR' : Integrable (fun x=>reflTerm a α n j l x+conj (reflTerm a α n j l x)) :=
    HR.add ((Complex.conjCLE.toContinuousLinearMap).integrable_comp HR)
  calc
    _ = ∫ x in Ioi (0:ℝ),(directTerm a α n j l x+conj (directTerm a α n j l x)+
      (reflTerm a α n j l x+conj (reflTerm a α n j l x)))/(2*(Real.pi:ℂ)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x hx
      rw [Hn a ha j hj l hl x hx]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [integral_mul_const,integral_add HD'.integrableOn HR'.integrableOn]
      have E1 := halfline_extension _ HD (ae_of_all _ (fun x=>by
        rcases eq_or_lt_of_le ha with rfl|h
        · exact direct_symm_crit α n j l x hJ hL
        · exact direct_symm a α n j l x h hJ hL))
      have E2 := halfline_extension _ HR (ae_of_all _ (fun x=>by
        rcases eq_or_lt_of_le ha with rfl|h
        · exact refl_symm_crit α n j l x hα hJ hL
        · exact refl_symm a α n j l x h hα hJ hL))
      rw [← E1,← E2]


theorem Ukeep_entry_nonneg (a α : ℝ) (ha:0≤a) (hα:1/2≤α) (n j l:ℕ) :
    (∫ x in Ioi (0:ℝ),entryNorm a α n j l x)=
      ((Real.sqrt (X α j)*Real.sqrt (X α l)*smoothOp α hα (Ukeep a n) (lp.single 2 l 1) j:ℝ):ℂ) := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact Ukeep_entry_crit α hα n j l
  · exact Ukeep_entry a α h hα n j l

theorem Ukeep_split_entry_nonneg (a α:ℝ) (ha:0≤a) (hα:1/2≤α) (n j l:ℕ) :
    smoothOp α hα (Wspec a) (lp.single 2 l 1) j =
    smoothOp α hα (Ukeep a n) (lp.single 2 l 1) j + smoothOp α hα (Uomit a (ρ n)) (lp.single 2 l 1) j := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact Ukeep_split_entry_crit α hα n j l
  · exact Ukeep_split_entry a α h hα n j l

#print axioms Wc_conj_nonneg
#print axioms pointwise_expansion_uniform
#print axioms entry_integral_uniform
#print axioms Ukeep_entry_nonneg
#print axioms Ukeep_split_entry_nonneg
end Hilbert18EntryUniform
