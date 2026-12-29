import HilbertComplexSolution

open Filter Set
open scoped Topology Matrix.Norms.Operator Matrix
namespace HilbertSolutionAsymptotic
open HilbertComplexSolution HilbertComplexError HilbertExactTransfer HilbertWaveFrequency HilbertBasisResidual HilbertTransferMatrix HilbertInverseBasisBound HilbertAnalytic
set_option maxHeartbeats 1000000

theorem phase_add (L M a : ℝ) : phase (L+M) a=phase L a*phase M a := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem phase_trig (L a : ℝ) : phase L a=(Real.cos (a*L):ℂ)+(Real.sin (a*L):ℂ)*Complex.I := by
  rw [phase,← Complex.ofReal_mul,Complex.exp_mul_I,Complex.ofReal_cos,Complex.ofReal_sin]

theorem linComb_sub (A B : HilbertInverseBasis.Mat) (a : ℝ) (i : Fin 2) :
    linComb (A-B) a i=linComb A a i-linComb B a i := by
  unfold linComb
  rw [Matrix.sub_apply,Matrix.sub_apply]
  push_cast
  ring

theorem linComb_one (a : ℝ) :
    linComb (1:HilbertInverseBasis.Mat) a 0=1 ∧ linComb (1:HilbertInverseBasis.Mat) a 1=freqI a := by
  constructor <;> simp [linComb,Matrix.one_apply]

theorem normlinComb_tendsto_zero (Pseq : ℕ→HilbertInverseBasis.Mat) (a : ℝ) (i : Fin 2)
    (h : Tendsto Pseq atTop (𝓝 1)) :
    Tendsto (fun k => linComb (Pseq k-1) a i) atTop (𝓝 0) := by
  have hsub : Tendsto (fun k => Pseq k-1) atTop (𝓝 (0:HilbertInverseBasis.Mat)) := by simpa using h.sub_const 1
  have H0 := (complexEntry i 0).continuous.continuousAt.tendsto.comp hsub
  have H1 := (complexEntry i 1).continuous.continuousAt.tendsto.comp hsub
  have H := H0.add (H1.const_mul (freqI a))
  simpa [linComb,complexEntry_apply,Function.comp_apply] using H

theorem normalized_sol_error (b σ a : ℝ) (k : ℕ) (hb : 0<b) (ha : a≠0) :
    ((Real.sqrt (b+k):ℝ):ℂ)*sol b σ k a-phase (Real.log (b+k)) a=
      phase (Real.log b) a*
      ((Real.cos (a*Real.log ((b+k)/b)):ℂ)*linComb (P b σ k a-1) a 0+
        ((trig true (Real.log ((b+k)/b)) a:ℝ):ℂ)*linComb (P b σ k a-1) a 1) := by
  let X := b+(k:ℝ)
  let L := Real.log (X/b)
  have hx : 0<X := by dsimp [X]; positivity
  have E : Real.log X=Real.log b+L := by dsimp [L]; rw [Real.log_div hx.ne' hb.ne']; ring
  change ((Real.sqrt X:ℝ):ℂ)*sol b σ k a-phase (Real.log X) a=
    phase (Real.log b) a*((Real.cos (a*L):ℂ)*linComb (P b σ k a-1) a 0+((trig true L a:ℝ):ℂ)*linComb (P b σ k a-1) a 1)
  rw [E,phase_add,phase_trig L a,linComb_sub,linComb_sub,(linComb_one a).1,(linComb_one a).2]
  have Hr : trig true L a=Real.sin (a*L)/a := divided_sine_eq a L ha
  have Htr : ((trig true L a:ℝ):ℂ)*freqI a=(Real.sin (a*L):ℂ)*Complex.I := by
    rw [Hr,freqI]
    push_cast
    have hca : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha
    field_simp
  unfold sol linComb state
  change _=_
  simp only [Matrix.mul_apply,Fin.sum_univ_two,U,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons,u]
  change _=_
  rw [show Real.log ((b+(k:ℝ))/b)=L by rfl]
  simp only [trig,if_false,Bool.false_eq_true] at *
  simp only [if_true] at Hr ⊢
  rw [Hr]
  unfold freqI
  push_cast
  have hsq : ((Real.sqrt X:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  have hca : (a:ℂ)≠0 := Complex.ofReal_ne_zero.mpr ha
  dsimp [X] at hsq ⊢
  field_simp [hsq,hca]
  ring

theorem solution_asymptotic (b σ a : ℝ) (hb : 0<b) (ha : a≠0)
    (hP : Tendsto (fun k => P b σ k a) atTop (𝓝 1)) :
    Tendsto (fun k : ℕ => ((Real.sqrt (b+k):ℝ):ℂ)*sol b σ k a-phase (Real.log (b+k)) a) atTop (𝓝 0) := by
  have H0 := normlinComb_tendsto_zero _ a 0 hP
  have H1 := normlinComb_tendsto_zero _ a 1 hP
  have Hb0 : IsBoundedUnder (·≤·) atTop (norm ∘ (fun k : ℕ => (Real.cos (a*Real.log ((b+k)/b)):ℂ))) :=
    ⟨1,by
      change ∀ᶠ k : ℕ in atTop, ‖(Real.cos (a*Real.log ((b+k)/b)):ℂ)‖≤1
      exact Eventually.of_forall (fun k => by rw [Complex.norm_real,Real.norm_eq_abs]; exact Real.abs_cos_le_one _)⟩
  have Hb1 : IsBoundedUnder (·≤·) atTop (norm ∘ (fun k : ℕ => ((trig true (Real.log ((b+k)/b)) a:ℝ):ℂ))) := by
    refine ⟨1/|a|,?_⟩
    change ∀ᶠ k : ℕ in atTop, ‖((trig true (Real.log ((b+k)/b)) a:ℝ):ℂ)‖≤_
    apply Eventually.of_forall
    intro k
    rw [Complex.norm_real,Real.norm_eq_abs,show trig true (Real.log ((b+k)/b)) a=Real.sin (a*Real.log ((b+k)/b))/a from divided_sine_eq a _ ha,abs_div]
    exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
  have H := (isBoundedUnder_le_mul_tendsto_zero Hb0 H0).add (isBoundedUnder_le_mul_tendsto_zero Hb1 H1)
  have H' := H.const_mul (phase (Real.log b) a)
  simpa only [zero_add,mul_zero,normalized_sol_error b σ a _ hb ha] using H'

#print axioms normalized_sol_error
#print axioms solution_asymptotic
end HilbertSolutionAsymptotic
