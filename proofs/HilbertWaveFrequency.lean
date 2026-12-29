import HilbertTransfer

open Filter Finset
open scoped Topology
namespace HilbertWaveFrequency
open HilbertTransfer
set_option maxHeartbeats 1000000

noncomputable def s (a : ℝ) : ℂ := -1/2+(a:ℂ)*Complex.I

noncomputable def phase (L a : ℝ) : ℂ := Complex.exp ((a:ℂ)*(L:ℂ)*Complex.I)

theorem phase_norm (L a : ℝ) : ‖phase L a‖=1 := by
  rw [phase,Complex.norm_exp]
  have H : (((a:ℂ)*(L:ℂ)*Complex.I)).re=0 := by simp [Complex.mul_re]
  rw [H,Real.exp_zero]

theorem ofReal_hasDeriv (a : ℝ) : HasDerivAt (fun b : ℝ => (b:ℂ)) 1 a := by
  simpa using Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt a (hasDerivAt_id a)

theorem phase_hasDeriv (L a : ℝ) :
    HasDerivAt (phase L) (((L:ℂ)*Complex.I)*phase L a) a := by
  have H := ((ofReal_hasDeriv a).mul_const (L:ℂ)).mul_const Complex.I
  have H' := H.cexp
  convert H' using 1 <;> simp [phase] <;> ring

theorem s_hasDeriv (a : ℝ) : HasDerivAt s Complex.I a := by
  change HasDerivAt (fun b : ℝ => -1/2+(b:ℂ)*Complex.I) Complex.I a
  simpa only [one_mul] using ((ofReal_hasDeriv a).mul_const Complex.I).const_add (-1/2:ℂ)

noncomputable def jet (L : ℝ) : ℕ→ℕ→ℝ→ℂ
  | 0,l,a => ((L:ℂ)*Complex.I)^l*phase L a
  | p+1,l,a => (s a-(p:ℂ))*jet L p l a + (l:ℂ)*Complex.I*jet L p (l-1) a

theorem jet_zero (L : ℝ) (p : ℕ) (a : ℝ) :
    jet L p 0 a=falling (s a) p*phase L a := by
  induction p with
  | zero => simp [jet,falling]
  | succ p ih => simp [jet,falling,ih]; ring

theorem jet_hasDeriv (L : ℝ) (p l : ℕ) (a : ℝ) :
    HasDerivAt (jet L p l) (jet L p (l+1) a) a := by
  induction p generalizing l with
  | zero =>
    have H := (phase_hasDeriv L a).const_mul (((L:ℂ)*Complex.I)^l)
    convert H using 1
    · simp [jet,pow_succ]; ring
  | succ p ih =>
    have H1 := ((s_hasDeriv a).sub_const (p:ℂ)).mul (ih l)
    have H2 := (ih (l-1)).const_mul ((l:ℂ)*Complex.I)
    have H := H1.add H2
    cases l with
    | zero =>
      convert H using 1
      simp [jet]; ring
    | succ l =>
      convert H using 1
      simp only [jet,Nat.add_sub_cancel, Nat.cast_succ]
      ring

theorem jet_iteratedDeriv (L : ℝ) (p l : ℕ) (a : ℝ) :
    iteratedDeriv l (fun b => falling (s b) p*phase L b) a=jet L p l a := by
  induction l generalizing a with
  | zero => simpa using (jet_zero L p a).symm
  | succ l ih =>
    rw [iteratedDeriv_succ]
    have E : iteratedDeriv l (fun b => falling (s b) p*phase L b)=jet L p l := funext ih
    rw [E,(jet_hasDeriv L p l a).deriv]

theorem affine_norm_bound (a : ℝ) (p : ℕ) :
    ‖s a-(p:ℂ)‖≤(p:ℝ)+1+|a| := by
  rw [s,show (-1/2:ℂ)+(a:ℂ)*Complex.I-(p:ℂ)=-((p:ℂ)+1/2)+(a:ℂ)*Complex.I by ring]
  calc
    _ ≤ ‖-((p:ℂ)+1/2)‖+‖(a:ℂ)*Complex.I‖ := norm_add_le _ _
    _ ≤ (p:ℝ)+1/2+|a| := by
      rw [norm_neg,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
      apply add_le_add_right
      calc
        _ ≤ ‖(p:ℂ)‖+‖(1/2:ℂ)‖ := norm_add_le _ _
        _ = _ := by rw [Complex.norm_natCast,norm_div,norm_one,Complex.norm_two]
    _ ≤ _ := by linarith

theorem jet_bound (L a : ℝ) (p l : ℕ) :
    ‖jet L p l a‖≤((p:ℝ)+l+1+|a|)^p*(1+|L|)^l := by
  induction p generalizing l with
  | zero =>
    rw [jet,norm_mul,norm_pow,norm_mul,Complex.norm_real,Complex.norm_I,mul_one,phase_norm,mul_one,pow_zero,one_mul,Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) _
  | succ p ih =>
    let B : ℝ := (p:ℝ)+1+l+1+|a|
    let K : ℝ := 1+|L|
    have hB : 0≤B := by dsimp [B]; positivity
    have hK : 1≤K := by dsimp [K]; linarith [abs_nonneg L]
    have hp : ‖jet L p l a‖≤B^p*K^l := by
      apply (ih l).trans
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      dsimp [B]
      linarith
    have hprev : ‖jet L p (l-1) a‖≤B^p*K^l := by
      apply (ih (l-1)).trans
      have hl : ((l-1:ℕ):ℝ)≤l := by exact_mod_cast Nat.sub_le l 1
      apply mul_le_mul
      · apply pow_le_pow_left₀ (by positivity)
        dsimp [B]; linarith
      · exact pow_le_pow_right₀ hK (Nat.sub_le l 1)
      · positivity
      · positivity
    rw [jet]
    calc
      _ ≤ ‖(s a-(p:ℂ))*jet L p l a‖ + ‖(l:ℂ)*Complex.I*jet L p (l-1) a‖ := norm_add_le _ _
      _ = ‖s a-(p:ℂ)‖*‖jet L p l a‖ + (l:ℝ)*‖jet L p (l-1) a‖ := by
        rw [norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_I,mul_one]
      _ ≤ ((p:ℝ)+1+|a|)*(B^p*K^l)+(l:ℝ)*(B^p*K^l) := by
        apply add_le_add
        · exact mul_le_mul (affine_norm_bound a p) hp (norm_nonneg _) (by positivity)
        · exact mul_le_mul_of_nonneg_left hprev (by positivity)
      _ ≤ B^(p+1)*K^l := by
        rw [pow_succ]
        calc
          _ = ((p:ℝ)+1+|a|+l)*(B^p*K^l) := by ring
          _ ≤ B*(B^p*K^l) := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (by positivity)
          _ = _ := by ring
      _ = _ := by dsimp [B,K]; push_cast; rfl

#print axioms phase_hasDeriv
#print axioms jet_iteratedDeriv
#print axioms jet_bound
end HilbertWaveFrequency
