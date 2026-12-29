import HilbertGrowingFrequency
import HilbertLocalProduct

open Filter Set Finset
open scoped Topology Matrix.Norms.Operator NNReal
namespace HilbertComplexError
open HilbertExactTransfer HilbertGrowingFrequency HilbertJetNorm HilbertJetAlgebra HilbertLocalProduct HilbertMatrixJet HilbertInverseBasis
set_option maxHeartbeats 1000000

theorem mat_entry_le_norm (A : Mat) (i j : Fin 2) : |A i j|≤‖A‖ := by
  rw [← Real.norm_eq_abs,Matrix.linfty_opNorm_def]
  change (↑‖A i j‖₊:ℝ)≤_
  apply NNReal.coe_le_coe.mpr
  exact (single_le_sum (s:=Finset.univ) (f:=fun j : Fin 2 => ‖A i j‖₊)
    (fun j hj => zero_le _) (Finset.mem_univ j)).trans (Finset.le_sup (f:=fun i : Fin 2 => ∑ j : Fin 2, ‖A i j‖₊) (Finset.mem_univ i))

noncomputable def complexEntry (i j : Fin 2) : Mat→L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (entryCLM i j)

theorem complexEntry_apply (i j : Fin 2) (A : Mat) : complexEntry i j A=((A i j:ℝ):ℂ) := rfl

theorem complexEntry_deriv (f : ℝ→Mat) (x : ℝ) (m : ℕ) (hf : ContDiffAt ℝ m f x) (i j : Fin 2) :
    iteratedDeriv m (fun z => complexEntry i j (f z)) x=complexEntry i j (iteratedDeriv m f x) := by
  change iteratedDeriv m ((complexEntry i j) ∘ f) x=_
  rw [iteratedDeriv_eq_iteratedFDeriv,(complexEntry i j).iteratedFDeriv_comp_left hf le_rfl]
  rfl

noncomputable def freqI (a : ℝ) : ℂ := (a:ℂ)*Complex.I

theorem freqI_hasDeriv (a : ℝ) : HasDerivAt freqI Complex.I a := by
  simpa [freqI] using (HilbertWaveFrequency.ofReal_hasDeriv a).mul_const Complex.I

theorem freqI_smooth (a : ℝ) (m : ℕ) : ContDiffAt ℝ m freqI a := by
  unfold freqI
  exact Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const

theorem freqI_deriv_bound (a : ℝ) (m : ℕ) : ‖iteratedDeriv m freqI a‖≤1+|a| := by
  cases m with
  | zero => simp [freqI]
  | succ m =>
    have H : deriv freqI=(fun _ => Complex.I) := funext (fun a => (freqI_hasDeriv a).deriv)
    rw [iteratedDeriv_succ',H]
    cases m
    · simp
    · rw [iteratedDeriv_succ']
      simp only [deriv_const']
      have E (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℂ))=fun _ => 0 := by
        induction n with
        | zero => rfl
        | succ n ih => rw [iteratedDeriv_succ,ih,deriv_const']
      rw [E,norm_zero]
      positivity

noncomputable def error (b σ a : ℝ) : ℂ :=
  complexEntry 0 0 ((P b σ 0-1) a)+freqI a*complexEntry 0 1 ((P b σ 0-1) a)

theorem error_bound (b σ a : ℝ) (hP : ContDiffAt ℝ 5 (P b σ 0) a) (m : ℕ) (hm : m≤5) :
    ‖iteratedDeriv m (error b σ) a‖≤
      3960*(1+|a|)*jet5 (P b σ 0-1) a := by
  let F := P b σ 0-1
  let f := fun z => complexEntry 0 0 (F z)
  let g := fun z => complexEntry 0 1 (F z)
  have hF : ContDiffAt ℝ 5 F a := hP.sub contDiffAt_const
  have hJ := jet5_nonneg F a
  have HG (i j : Fin 2) (l : ℕ) (hl : l≤5) :
      ‖iteratedDeriv l (fun z => complexEntry i j (F z)) a‖≤120*jet5 F a := by
    rw [complexEntry_deriv F a l (hF.of_le (by exact_mod_cast hl)),complexEntry_apply,Complex.norm_real,Real.norm_eq_abs]
    have H := (mat_entry_le_norm (iteratedDeriv l F a) i j).trans (jet5_deriv_le F a l hl)
    have hfac : (l.factorial:ℝ)≤120 := by interval_cases l <;> norm_num [Nat.factorial]
    exact H.trans (mul_le_mul_of_nonneg_right hfac hJ)
  have hf : ContDiffAt ℝ m f a := (complexEntry 0 0).contDiff.contDiffAt.comp a (hF.of_le (by exact_mod_cast hm))
  have hg : ContDiffAt ℝ m g a := (complexEntry 0 1).contDiff.contDiffAt.comp a (hF.of_le (by exact_mod_cast hm))
  have hI := freqI_smooth a m
  change ‖iteratedDeriv m (fun z => f z+freqI z*g z) a‖≤_
  rw [show (fun z => f z+freqI z*g z)=f+(fun z => freqI z*g z) from rfl,iteratedDeriv_add hf (hI.mul hg)]
  have HP := local_mul_deriv_bound freqI g a m hI hg (1+|a|) (120*jet5 F a)
    (by positivity) (by positivity) (fun l hl => freqI_deriv_bound a l)
    (fun l hl => HG 0 1 l (hl.trans hm))
  have Hpow : (2:ℝ)^m≤32 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
  calc
    _ ≤ ‖iteratedDeriv m f a‖+‖iteratedDeriv m (fun z => freqI z*g z) a‖ := norm_add_le _ _
    _ ≤ 120*jet5 F a+(2:ℝ)^m*(1+|a|)*(120*jet5 F a) := add_le_add (HG 0 0 m hm) HP
    _ ≤ 120*jet5 F a+32*(1+|a|)*(120*jet5 F a) := by gcongr
    _ ≤ _ := by
      dsimp [F] at *
      nlinarith [mul_nonneg (abs_nonneg a) hJ]

theorem growing_error_bound (σ : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ b : ℝ in atTop,
      ∀ a, |a|≤2*b^(1/8:ℝ) → ∀ m≤5,
        ‖iteratedDeriv m (error b σ) a‖≤C*(12+|a|)^5/b^2 := by
  obtain ⟨C,hC,H⟩ := growing_products σ
  refine ⟨3960*C,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with b h hb a ha m hm
  have hbpow : 0<b^(1/8:ℝ) := by positivity
  have hx : a∈Ioo (-(3*b^(1/8:ℝ))) (3*b^(1/8:ℝ)) := abs_lt.mp (by linarith)
  have hP := (h.1 0).contDiffAt (isOpen_Ioo.mem_nhds hx)
  calc
    _ ≤ 3960*(1+|a|)*jet5 (P b σ 0-1) a := error_bound b σ a hP m hm
    _ ≤ 3960*(1+|a|)*(C*(12+|a|)^4/b^2) := by gcongr; exact h.2.1 a ha
    _ ≤ 3960*(12+|a|)*(C*(12+|a|)^4/b^2) := by gcongr; linarith
    _ = _ := by ring

#print axioms mat_entry_le_norm
#print axioms complexEntry_deriv
#print axioms error_bound
#print axioms growing_error_bound
end HilbertComplexError
