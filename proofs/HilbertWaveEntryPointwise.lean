import HilbertWaveKernelAlgebra
import HilbertActualWaveError
import HilbertWReal
open Filter Set Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace HilbertWaveEntryPointwise
open HilbertWaveKernelAlgebra HilbertWaveDensity HilbertActualWaveError HilbertWReal HilbertReflectedPole HilbertFrequencyCutoff HilbertCutErrorBound
set_option maxHeartbeats 1000000

noncomputable def directTerm (a α : ℝ) (n j l : ℕ) (x : ℝ) : ℂ :=
    HilbertWaveFrequency.phase (Real.log (X α j)-Real.log (X α l)) x*
      ((1+E α j false x)*(1+E α l true x))*(keepC n x*Wc a (x:ℂ))

noncomputable def reflTerm (a α : ℝ) (n j l : ℕ) (x : ℝ) : ℂ :=
    HilbertWaveFrequency.phase (Real.log (X α j)+Real.log (X α l)) x*
      ((1+E α j false x)*(1+E α l false x))*(keepC n x*reflected a (α-1/2) (x:ℂ))

noncomputable def entryNorm (a α : ℝ) (n j l : ℕ) (x : ℝ) : ℂ :=
  ((Real.sqrt (X α j)*DualHahnCore.q α (x^2) j:ℝ):ℂ)*
  ((Real.sqrt (X α l)*DualHahnCore.q α (x^2) l:ℝ):ℂ)*
  (DualHahnGamma.density α x:ℂ)*(keepC n x*Wc a (x:ℂ))

theorem E_false (α : ℝ) (j : ℕ) (x : ℝ) :
    E α j false x=HilbertWaveLemma.E α j x := rfl

theorem E_true (α : ℝ) (j : ℕ) (x : ℝ) :
    E α j true x=HilbertWaveLemma.E α j (-x) := rfl

theorem q_scaled (α : ℝ) (j : ℕ) (x : ℝ) (hα : 1/2≤α)
    (H : (DualHahnCore.q α (x^2) j:ℂ)=
       ((1/Real.sqrt (HilbertWaveLemma.X α j):ℝ):ℂ)*
       (HilbertWaveLemma.principal α x j+conj (HilbertWaveLemma.principal α x j))) :
    ((Real.sqrt (X α j)*DualHahnCore.q α (x^2) j:ℝ):ℂ)=
      B α x*(HilbertWaveFrequency.phase (Real.log (X α j)) x*(1+E α j false x))+
      conj (B α x*(HilbertWaveFrequency.phase (Real.log (X α j)) x*(1+E α j false x))) := by
  have hX : 0<X α j := by unfold X;positivity
  have hsq : (Real.sqrt (X α j):ℂ)≠0 := ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hX)
  have HE : HilbertWaveLemma.X α j=X α j := rfl
  rw [HE] at H
  push_cast at H ⊢
  rw [H]
  rw [← mul_assoc]
  rw [show (Real.sqrt (X α j):ℂ)*(1/(Real.sqrt (X α j):ℂ))=1 by field_simp [hsq],one_mul]
  unfold HilbertWaveLemma.principal
  rw [HE,← B_amplitude,← E_false]
  ring

theorem pointwise_expansion (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,∀ x:ℝ,0<x→
      entryNorm a α n j l x =
      (directTerm a α n j l x+conj (directTerm a α n j l x)+
       reflTerm a α n j l x+conj (reflTerm a α n j l x))/(2*(Real.pi:ℂ)) := by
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
    have HR := reflected_eq a (α-1/2) (x:ℂ) (by simpa using hx.ne')
    have HK : conj (keepC n x)=keepC n x := by simp [keepC]
    unfold directTerm reflTerm
    rw [HR]
    simp only [map_mul,map_add,map_one,HK,Wc_conj a x ha]
    ring
  · have Hk : keepC n x=0 := by
      unfold keepC
      rw [keep_high n hn x (by rw [abs_of_pos hx];exact (le_of_not_ge Hwin))]
      simp
    simp [entryNorm,directTerm,reflTerm,Hk]

#print axioms q_scaled
#print axioms pointwise_expansion
end HilbertWaveEntryPointwise
