import HilbertWOmittedScale
import Mathlib.Analysis.Calculus.ContDiff.Bounds
open Filter Set Finset
open scoped Topology
namespace HilbertFrequencyCutoff
open HilbertWOmittedScale HilbertScaledCutoff GreenSmoothSymbol
set_option maxHeartbeats 1000000

noncomputable def psi (s : ℝ) : ℝ := if s≤1 then 1 else 1-bump s⁻¹

theorem psi_eq (s : ℝ) (hs : 0<s) : psi s=1-bump s⁻¹ := by
  unfold psi
  split
  · rename_i h
    rw [bump_zero _ ((one_le_inv₀ hs).2 h),sub_zero]
  · rfl

theorem psi_smooth (m : ℕ) : ContDiff ℝ m psi := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases h : s<1
  · apply (contDiffAt_const : ContDiffAt ℝ m (fun _ : ℝ=> (1:ℝ)) s).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht
    simp [psi,le_of_lt (show t<1 from ht)]
  · have hs : 0<s := by linarith
    have H : ContDiffAt ℝ m (fun t:ℝ=>1-bump t⁻¹) s :=
      contDiffAt_const.sub ((bump_smooth m).contDiffAt.comp s (contDiffAt_id.inv hs.ne'))
    apply H.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hs] with t ht
    exact psi_eq t ht

theorem psi_zero (s : ℝ) (hs : 2≤s) : psi s=0 := by
  rw [psi_eq s (by linarith),bump_one]
  · norm_num
  · simpa [one_div] using inv_anti₀ (by norm_num : 0<(2:ℝ)) hs

theorem psi_deriv_bound (m : ℕ) :
    ∃ C>0, ∀ s:ℝ, 0≤s→∀ j≤m,‖iteratedDeriv j psi s‖≤C := by
  have H (j : ℕ) : ∃ M : ℝ,∀ s∈Icc (0:ℝ) 2, ‖iteratedDeriv j psi s‖≤M :=
    isCompact_Icc.exists_bound_of_continuousOn ((psi_smooth j).continuous_iteratedDeriv' j).continuousOn
  choose M HM using H
  let C := 1+∑ j∈range (m+1),|M j|
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro s hs j hj
  by_cases h : s≤2
  · have H1 := HM j s ⟨hs,h⟩
    have H2 : |M j|≤∑ k∈range (m+1),|M k| :=
      single_le_sum (f:=fun k=>|M k|) (fun k _=>abs_nonneg _) (mem_range.mpr (by omega))
    exact H1.trans ((le_abs_self _).trans (by dsimp [C];linarith))
  · have E : psi =ᶠ[𝓝 s] (fun _ : ℝ => (0:ℝ)) := by
      filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with t ht
      exact psi_zero t ht.le
    rw [E.iteratedDeriv_eq j,iteratedDeriv_zero_fun]
    exact norm_zero.trans_le (by dsimp [C];positivity)

noncomputable def inner (ρ x : ℝ) : ℝ := ρ*(x^2+1/4)
noncomputable def keep (n : ℕ) (x : ℝ) : ℝ := 1-cutoff (ρ n) (res x)

theorem keep_eq (n : ℕ) : keep n=psi ∘ inner (ρ n) := by
  funext x
  have H : 0 < inner (ρ n) x := by
    have h := ρ_pos n
    unfold inner; positivity
  rw [Function.comp_apply,psi_eq _ H]
  unfold keep cutoff inner res
  rw [mul_inv_rev,mul_comm]

theorem keep_smooth (n m : ℕ) : ContDiff ℝ m (keep n) := by
  rw [keep_eq]
  exact (psi_smooth m).comp (by unfold inner;fun_prop)

theorem keep_low (n : ℕ) (x : ℝ) (hx : |x|≤(n:ℝ)^(1/8:ℝ)) : keep n x=1 := by
  rw [keep,omit_zero_low n x hx,sub_zero]

theorem keep_high (n : ℕ) (hn : 1≤n) (x : ℝ) (hx : 2*(n:ℝ)^(1/8:ℝ)≤|x|) : keep n x=0 := by
  rw [keep,omit_one_high n hn x hx,sub_self]

theorem inner_deriv (ρ : ℝ) : deriv (inner ρ)=fun x=>2*ρ*x := by
  funext x
  have H : HasDerivAt (fun t:ℝ=>t^2+1/4) (2*x) x := by
    convert ((hasDerivAt_id x).pow 2).add_const (1/4) using 1 <;> simp
  calc
    deriv (inner ρ) x=ρ*(2*x) := (H.const_mul ρ).deriv
    _ = _ := by ring

theorem inner_deriv2 (ρ : ℝ) : iteratedDeriv 2 (inner ρ)=fun _=>2*ρ := by
  rw [show (2:ℕ)=1+1 by rfl,iteratedDeriv_succ,iteratedDeriv_one,inner_deriv]
  funext x
  simpa using ((hasDerivAt_id x).const_mul (2*ρ)).deriv

theorem inner_higher (ρ : ℝ) (j : ℕ) : iteratedDeriv (j+3) (inner ρ)=fun _=>0 := by
  induction j with
  | zero => rw [show 0+3=2+1 by rfl,iteratedDeriv_succ,inner_deriv2]; funext x; simp
  | succ j ih => rw [show j+1+3=j+3+1 by omega,iteratedDeriv_succ,ih]; funext x; simp

theorem inner_bound (ρ x : ℝ) (hρ : 0≤ρ) (hρ' : ρ≤1) (j : ℕ) (hj : 1≤j) :
    ‖iteratedDeriv j (inner ρ) x‖≤(2*(1+|x|))^j := by
  rcases j with _|j
  · omega
  rcases j with _|j
  · rw [iteratedDeriv_one,inner_deriv,Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg hρ]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right hρ' (abs_nonneg x)]
  rcases j with _|j
  · rw [inner_deriv2,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    norm_num
    nlinarith [abs_nonneg x,sq_nonneg (|x|)]
  · rw [show j+1+1+1=j+3 by omega,inner_higher,norm_zero]
    positivity

theorem rho_le_one (n : ℕ) (hn : 1≤n) : ρ n≤1 := by
  unfold ρ
  apply inv_le_one_of_one_le₀
  have H : (1:ℝ)≤n := by exact_mod_cast hn
  linarith [Real.one_le_rpow H (by norm_num : 0≤(1/4:ℝ))]

theorem keep_deriv_bound (m : ℕ) :
    ∃ C>0,∀ n≥1,∀ x:ℝ,∀ j≤m,
      ‖iteratedDeriv j (keep n) x‖≤C*(1+|x|)^m := by
  obtain ⟨B,hB,H⟩:=psi_deriv_bound m
  refine ⟨(m.factorial:ℝ)*B*2^m,by positivity,?_⟩
  intro n hn x j hj
  rw [keep_eq,← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have H0 := norm_iteratedFDeriv_comp_le (psi_smooth m)
    (show ContDiff ℝ m (inner (ρ n)) from by unfold inner;fun_prop) (n:=j) (by exact_mod_cast hj) x
    (C:=B) (D:=2*(1+|x|))
    (fun i hi=>by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv];exact H _ (by have h := ρ_pos n; unfold inner; positivity) i (hi.trans hj))
    (fun i hi hi' => by rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv];exact inner_bound _ _ (ρ_pos n).le (rho_le_one n hn) i hi)
  refine H0.trans ?_
  rw [mul_pow] at H0
  have Hf : (j.factorial:ℝ)≤m.factorial := by exact_mod_cast Nat.factorial_le hj
  have Hp := pow_le_pow_right₀ (show (1:ℝ)≤1+|x| by linarith [abs_nonneg x]) hj
  have H2 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hj
  calc
    _ = (j.factorial:ℝ)*B*2^j*(1+|x|)^j := by rw [mul_pow];ring
    _ ≤ _ := by gcongr

#print axioms psi_smooth
#print axioms keep_eq
#print axioms keep_deriv_bound
end HilbertFrequencyCutoff
