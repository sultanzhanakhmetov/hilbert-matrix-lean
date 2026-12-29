import HilbertWaveEntryPointwise
import HilbertEvenExtension
open Filter Set Complex MeasureTheory
open scoped Topology ComplexConjugate
namespace HilbertWaveEntryIntegral
open HilbertWaveEntryPointwise HilbertWaveKernelAlgebra HilbertActualWaveError HilbertWReal HilbertReflectedPole HilbertCutErrorBound HilbertFrequencyCutoff HilbertWaveErrorProduct HilbertAmplitudeDerivatives HilbertEvenExtension
set_option maxHeartbeats 1000000

theorem keepC_even (n : ℕ) (x : ℝ) : keepC n (-x)=keepC n x := by
  unfold keepC keep GreenSmoothSymbol.res
  rw [neg_sq]

theorem keepC_conj (n : ℕ) (x : ℝ) : conj (keepC n x)=keepC n x := by simp [keepC]

theorem E_symm (α : ℝ) (j : ℕ) (r : Bool) (x : ℝ) (hj : 2≤X α j) :
    E α j r (-x)=conj (E α j r x) := by
  cases r
  · exact HilbertWaveSymmetry.error_symmetry _ _ _ hj
  · simpa [E] using HilbertWaveSymmetry.error_symmetry (X α j) ((α-1)/2) (-x) hj

theorem direct_symm (a α : ℝ) (n j l : ℕ) (x : ℝ) (ha : 0<a)
    (hj : 2≤X α j) (hl : 2≤X α l) :
    directTerm a α n j l (-x)=conj (directTerm a α n j l x) := by
  unfold directTerm
  rw [E_symm _ _ _ _ hj,E_symm _ _ _ _ hl,keepC_even,Wc_even _ _ ha]
  have HP : HilbertWaveFrequency.phase (Real.log (X α j)-Real.log (X α l)) (-x)=
      conj (HilbertWaveFrequency.phase (Real.log (X α j)-Real.log (X α l)) x) := by
    rw [phase_conj]
    unfold HilbertWaveFrequency.phase
    push_cast
    congr 1
    ring
  rw [HP]
  simp [map_mul,map_add,keepC_conj,Wc_conj a x ha]

theorem refl_symm (a α : ℝ) (n j l : ℕ) (x : ℝ) (ha : 0<a) (hα : 1/2≤α)
    (hj : 2≤X α j) (hl : 2≤X α l) :
    reflTerm a α n j l (-x)=conj (reflTerm a α n j l x) := by
  unfold reflTerm
  rw [E_symm _ _ _ _ hj,E_symm _ _ _ _ hl,keepC_even,reflected_conj a α x ha hα]
  have HP : HilbertWaveFrequency.phase (Real.log (X α j)+Real.log (X α l)) (-x)=
      conj (HilbertWaveFrequency.phase (Real.log (X α j)+Real.log (X α l)) x) := by
    rw [phase_conj]
    unfold HilbertWaveFrequency.phase
    push_cast
    congr 1
    ring
  rw [HP]
  simp [map_mul,map_add,keepC_conj]

noncomputable def generalTerm (n : ℕ) (T : ℝ) (f g A : ℝ→ℂ) (x : ℝ) : ℂ :=
    HilbertWaveFrequency.phase T x*((1+f x)*(1+g x))*(keepC n x*A x)

theorem generalTerm_split (n : ℕ) (T : ℝ) (f g A : ℝ→ℂ) (x : ℝ) :
    generalTerm n T f g A x=HilbertWaveFrequency.phase T x*(cutError n f g A x+keepC n x*A x) := by
  unfold generalTerm cutError errs
  ring

theorem generalTerm_integrable (n : ℕ) (hn : 1≤n) (T : ℝ) (f g A : ℝ→ℂ)
    (hA : ContDiff ℝ 5 A)
    (hf : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 f x)
    (hg : ∀ x, |x|≤2*(n:ℝ)^(1/8:ℝ)→ContDiffAt ℝ 5 g x) :
    Integrable (generalTerm n T f g A) := by
  have hc : Continuous (generalTerm n T f g A) := by
    change Continuous (fun x=>generalTerm n T f g A x)
    simp_rw [generalTerm_split]
    exact (by unfold HilbertWaveFrequency.phase;fun_prop : Continuous (HilbertWaveFrequency.phase T)).mul
      ((cutError_smooth n hn f g A hA hf hg).continuous.add ((keepC_smooth n 5).continuous.mul hA.continuous))
  apply hc.integrable_of_hasCompactSupport
  let R := 2*(n:ℝ)^(1/8:ℝ)
  apply HasCompactSupport.intro' (K:=Icc (-R) R) isCompact_Icc isClosed_Icc
  intro x hx
  have Hx : R≤|x| := by
    have hh : ¬ |x|≤R := fun h=>hx (abs_le.mp h)
    exact (lt_of_not_ge hh).le
  unfold generalTerm keepC
  rw [keep_high n hn x Hx]
  simp

theorem entry_integral (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,
      (∫ x in Ioi (0:ℝ),entryNorm a α n j l x)=
      ((∫ x:ℝ,directTerm a α n j l x)+(∫ x:ℝ,reflTerm a α n j l x))/(2*(Real.pi:ℂ)) := by
  obtain ⟨C,hC,H⟩:=local_bounds α hα
  filter_upwards [pointwise_expansion a α ha hα,H,eventually_ge_atTop (2:ℕ)] with n Hn HB hn j hj l hl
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
      rw [Hn j hj l hl x hx]
      ring
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [integral_mul_const,integral_add HD'.integrableOn HR'.integrableOn]
      have E1 := halfline_extension _ HD (ae_of_all _ (fun x=>direct_symm a α n j l x ha hJ hL))
      have E2 := halfline_extension _ HR (ae_of_all _ (fun x=>refl_symm a α n j l x ha hα hJ hL))
      rw [← E1,← E2]

#print axioms direct_symm
#print axioms refl_symm
#print axioms generalTerm_integrable
#print axioms entry_integral
end HilbertWaveEntryIntegral
