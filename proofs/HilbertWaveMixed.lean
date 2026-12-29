import HilbertWaveFrequency

open Filter Finset
open scoped Topology
namespace HilbertWaveMixed
open HilbertWaveFrequency HilbertTransfer
set_option maxHeartbeats 1000000

theorem phase_log_hasDeriv (a L : ℝ) :
    HasDerivAt (fun z => phase z a) (((a:ℂ)*Complex.I)*phase L a) L := by
  have H := (((ofReal_hasDeriv L).const_mul (a:ℂ)).mul_const Complex.I).cexp
  convert H using 1 <;> simp [phase] <;> ring

theorem jet_log_hasDeriv (a : ℝ) (p l : ℕ) (L : ℝ) :
    HasDerivAt (fun z => jet z p l a)
    (((a:ℂ)*Complex.I)*jet L p l a+(l:ℂ)*Complex.I*jet L p (l-1) a) L := by
  induction p generalizing l with
  | zero =>
    have H1 := ((ofReal_hasDeriv L).mul_const Complex.I).fun_pow l
    have H2 := H1.mul (phase_log_hasDeriv a L)
    convert H2 using 1
    simp only [jet,one_mul]
    ring
  | succ p ih =>
    have H1 := (ih l).const_mul (s a-(p:ℂ))
    have H2 := (ih (l-1)).const_mul ((l:ℂ)*Complex.I)
    have H := H1.add H2
    convert H using 1
    simp only [jet]
    ring

noncomputable def expnt (p : ℕ) : ℂ := -1/2-(p:ℂ)

noncomputable def mixed (b a : ℝ) (p l : ℕ) (x : ℝ) : ℂ :=
  (x:ℂ)^(expnt p)*jet (Real.log (x/b)) p l a

theorem expnt_re (p : ℕ) : (expnt p).re= -1/2-(p:ℝ) := by
  simp [expnt,Complex.div_re]

theorem expnt_ne (p : ℕ) : expnt p≠0 := by
  intro H
  have H' := congrArg Complex.re H
  rw [expnt_re,Complex.zero_re] at H'
  linarith [Nat.cast_nonneg (α:=ℝ) p]

theorem expnt_succ (p : ℕ) : expnt (p+1)=expnt p-1 := by
  simp [expnt,Nat.cast_succ]; ring

theorem mixed_frequency (b a : ℝ) (p l : ℕ) (x : ℝ) :
    HasDerivAt (fun z => mixed b z p l x) (mixed b a p (l+1) x) a :=
  (jet_hasDeriv (Real.log (x/b)) p l a).const_mul ((x:ℂ)^(expnt p))

theorem mixed_spatial (b a : ℝ) (p l : ℕ) (x : ℝ) (hx : 0<x) (hb : 0<b) :
    HasDerivAt (mixed b a p l) (mixed b a (p+1) l x) x := by
  have Hlog : HasDerivAt (fun y : ℝ => Real.log (y/b)) (1/x) x := by
    have H := ((hasDerivAt_id x).div_const b).log (div_ne_zero hx.ne' hb.ne')
    convert H using 1
    simp only [id_eq, one_div]
    field_simp
  have HJ := (jet_log_hasDeriv a p l (Real.log (x/b))).scomp x Hlog
  have HC := hasDerivAt_ofReal_cpow_const hx.ne' (expnt_ne p)
  have H := HC.mul HJ
  convert H using 1
  simp only [mixed,jet,expnt_succ,Function.comp_apply,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_one,div_eq_mul_inv,smul_eq_mul]
  have Hcp : (x:ℂ)^(expnt p)*(x:ℂ)⁻¹=(x:ℂ)^(expnt p-1) := by
    rw [← Complex.cpow_neg_one,← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx.ne'),sub_eq_add_neg]
  have Hs : s a-(p:ℂ)=expnt p+(a:ℂ)*Complex.I := by unfold s expnt; ring
  rw [Hs]
  calc
    _ = (x:ℂ)^(expnt p-1)*(expnt p*jet (Real.log (x/b)) p l a+
         ((a:ℂ)*Complex.I*jet (Real.log (x/b)) p l a+(l:ℂ)*Complex.I*jet (Real.log (x/b)) p (l-1) a)) := by ring
    _ = _ := by rw [← Hcp]; simp only [one_mul,Complex.ofReal_inv,div_eq_mul_inv]; ring

theorem mixed_spatial_iterated (b a : ℝ) (l p : ℕ) (x : ℝ) (hx : 0<x) (hb : 0<b) :
    iteratedDeriv p (mixed b a 0 l) x=mixed b a p l x := by
  induction p generalizing x with
  | zero => simp
  | succ p ih =>
    rw [iteratedDeriv_succ]
    have H : iteratedDeriv p (mixed b a 0 l) =ᶠ[𝓝 x] mixed b a p l :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) (fun y hy => ih y hy)
    rw [H.deriv_eq,(mixed_spatial b a p l x hx hb).deriv]

theorem mixed_frequency_iterated (b a : ℝ) (p l : ℕ) (x : ℝ) :
    iteratedDeriv l (fun z => mixed b z p 0 x) a=mixed b a p l x := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ]
    rw [show iteratedDeriv l (fun z => mixed b z p 0 x)=(fun z => mixed b z p l x) from funext ih]
    exact (mixed_frequency b a p l x).deriv

theorem mixed_norm_bound (b a : ℝ) (p l : ℕ) (x : ℝ) (hx : 0<x) :
    ‖mixed b a p l x‖≤x^(-1/2-(p:ℝ))*((p:ℝ)+l+1+|a|)^p*(1+|Real.log (x/b)|)^l := by
  rw [mixed,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx,expnt_re]
  exact (mul_le_mul_of_nonneg_left (jet_bound _ a p l) (Real.rpow_nonneg hx.le _)).trans_eq (by ring)

#print axioms jet_log_hasDeriv
#print axioms mixed_spatial
#print axioms mixed_spatial_iterated
#print axioms mixed_frequency_iterated
#print axioms mixed_norm_bound
end HilbertWaveMixed
