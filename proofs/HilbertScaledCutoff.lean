import HilbertLocalProduct
import HilbertFlatTaylorDerivatives
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
open Filter Set Finset
open scoped Topology
namespace HilbertScaledCutoff
open HilbertLocalProduct HilbertFlatTaylorDerivatives
set_option maxHeartbeats 1000000

noncomputable def bump (t : ℝ) := Real.smoothTransition (2-2*t)
noncomputable def cutoff (ρ u : ℝ) := bump (ρ⁻¹*u)
noncomputable def omitted (f : ℝ→ℝ) (ρ u : ℝ) := f u*cutoff ρ u

theorem bump_smooth (n : ℕ) : ContDiff ℝ n bump := by
  unfold bump
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

theorem bump_zero (t : ℝ) (ht : 1≤t) : bump t=0 := by
  unfold bump
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

theorem bump_one (t : ℝ) (ht : t≤1/2) : bump t=1 := by
  unfold bump
  exact Real.smoothTransition.one_of_one_le (by linarith)

theorem bump_deriv_bound : ∃ M>0, ∀ j≤3,∀ t∈Icc (0:ℝ) 1, |iteratedDeriv j bump t|≤M := by
  have H (j : ℕ) : ∃ M : ℝ, ∀ t∈Icc (0:ℝ) 1, ‖iteratedDeriv j bump t‖≤M := by
    exact isCompact_Icc.exists_bound_of_continuousOn ((bump_smooth j).continuous_iteratedDeriv' j).continuousOn
  obtain ⟨M0,H0⟩ := H 0
  obtain ⟨M1,H1⟩ := H 1
  obtain ⟨M2,H2⟩ := H 2
  obtain ⟨M3,H3⟩ := H 3
  simp only [Real.norm_eq_abs] at H0 H1 H2 H3
  let M := 1+|M0|+|M1|+|M2|+|M3|
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  intro j hj t ht
  interval_cases j
  · dsimp [M]; linarith [H0 t ht,le_abs_self M0,abs_nonneg M1,abs_nonneg M2,abs_nonneg M3]
  · dsimp [M]; linarith [H1 t ht,le_abs_self M1,abs_nonneg M0,abs_nonneg M2,abs_nonneg M3]
  · dsimp [M]; linarith [H2 t ht,le_abs_self M2,abs_nonneg M0,abs_nonneg M1,abs_nonneg M3]
  · dsimp [M]; linarith [H3 t ht,le_abs_self M3,abs_nonneg M0,abs_nonneg M1,abs_nonneg M2]

theorem cutoff_smooth (ρ : ℝ) (n : ℕ) : ContDiff ℝ n (cutoff ρ) := by
  unfold cutoff
  exact (bump_smooth n).comp (by fun_prop)

theorem cutoff_zero (ρ u : ℝ) (hρ : 0<ρ) (hu : ρ≤u) : cutoff ρ u=0 := by
  apply bump_zero
  rw [inv_mul_eq_div,one_le_div hρ]
  exact hu

theorem cutoff_one (ρ u : ℝ) (hρ : 0<ρ) (hu : u≤ρ/2) : cutoff ρ u=1 := by
  apply bump_one
  rw [inv_mul_eq_div,div_le_iff₀ hρ]
  linarith

theorem cutoff_bound (ρ : ℝ) (hρ : 0<ρ) (hρ1 : ρ≤1) (M : ℝ) (hM : 0<M)
    (H : ∀ j≤3,∀ t∈Icc (0:ℝ) 1, |iteratedDeriv j bump t|≤M)
    (u : ℝ) (hu : u∈Icc (0:ℝ) ρ) (j : ℕ) (hj : j≤3) :
    |iteratedDeriv j (cutoff ρ) u|≤M*(ρ⁻¹)^3 := by
  unfold cutoff
  rw [iteratedDeriv_comp_const_mul (bump_smooth j),abs_mul,abs_of_nonneg (by positivity : 0≤(ρ⁻¹)^j)]
  have Hu : ρ⁻¹*u∈Icc (0:ℝ) 1 := by
    rw [inv_mul_eq_div]
    exact ⟨div_nonneg hu.1 hρ.le,(div_le_one hρ).2 hu.2⟩
  have Hpow : (ρ⁻¹)^j≤(ρ⁻¹)^3 := pow_le_pow_right₀ ((one_le_inv₀ hρ).2 hρ1) hj
  calc
    _ ≤ (ρ⁻¹)^j*M := mul_le_mul_of_nonneg_left (H j hj _ Hu) (by positivity)
    _ ≤ (ρ⁻¹)^3*M := mul_le_mul_of_nonneg_right Hpow hM.le
    _ = _ := mul_comm _ _

theorem iteratedDeriv_zero_fun (n : ℕ) : iteratedDeriv n (fun _ : ℝ => (0:ℝ))=fun _=>0 := by
  rw [← iteratedDerivWithin_univ]
  exact HilbertFlatTaylor.iteratedDerivWithin_zero_fun n _

theorem omitted_at_zero_outside (f : ℝ→ℝ) (ρ u : ℝ) (hρ : 0<ρ) (hu : ρ<u) (n : ℕ) :
    iteratedDeriv n (omitted f ρ) u=0 := by
  have H : omitted f ρ =ᶠ[𝓝 u] (fun _ : ℝ=>0) := by
    filter_upwards [Ioi_mem_nhds hu] with z hz
    simp [omitted,cutoff_zero ρ z hρ (le_of_lt (show ρ<z from hz))]
  rw [H.iteratedDeriv_eq n,iteratedDeriv_zero_fun]

theorem omitted_smoothAt (f : ℝ→ℝ) (ρ u : ℝ) (n : ℕ) (h : ContDiffAt ℝ n f u) :
    ContDiffAt ℝ n (omitted f ρ) u := h.mul (cutoff_smooth ρ n).contDiffAt

theorem omitted_rate (f : ℝ→ℝ) (r : ℝ) (hr : 0<r)
    (hf : ∀ n : ℕ, ContDiffOn ℝ n f (Iio r)) (hz : ∀ x≤0,f x=0)
    (hf4 : ∀ u∈Icc (0:ℝ) 4,ContDiffAt ℝ 3 f u) :
    ∃ K>0,∀ p : ℕ,∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ),∀ u∈Icc (0:ℝ) 4,∀ j≤3,
      |iteratedDeriv j (omitted f ρ) u|≤K*ρ^p := by
  obtain ⟨M,hM,HM⟩ := bump_deriv_bound
  refine ⟨8*M,by positivity,?_⟩
  intro p
  have H0 := derivative_flat_uniform f r hr 0 (p+3) (hf _) hz
  have H1 := derivative_flat_uniform f r hr 1 (p+3) (hf _) hz
  have H2 := derivative_flat_uniform f r hr 2 (p+3) (hf _) hz
  have H3 := derivative_flat_uniform f r hr 3 (p+3) (hf _) hz
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1)),H0,H1,H2,H3] with ρ hρ hρ1 H0' H1' H2' H3'
  have hp0 : 0<ρ := hρ
  have hp1 : ρ≤1 := le_of_lt (show ρ<1 from hρ1)
  intro u hu j hj
  by_cases h : ρ<u
  · rw [omitted_at_zero_outside f ρ u hp0 h j,abs_zero]; positivity
  · have Hu : u∈Icc (0:ℝ) ρ := ⟨hu.1,le_of_not_gt h⟩
    have Hf : ContDiffAt ℝ j f u := (hf4 u hu).of_le (by exact_mod_cast hj)
    have Hg := (cutoff_smooth ρ j).contDiffAt (x:=u)
    have Hfb : ∀ i≤j, ‖iteratedDeriv i f u‖≤ρ^(p+3) := by
      intro i hi
      have hi3 : i≤3 := hi.trans hj
      rw [Real.norm_eq_abs]
      interval_cases i
      · exact H0' u Hu
      · exact H1' u Hu
      · exact H2' u Hu
      · exact H3' u Hu
    have Hgb : ∀ i≤j, ‖iteratedDeriv i (cutoff ρ) u‖≤M*(ρ⁻¹)^3 := by
      intro i hi
      rw [Real.norm_eq_abs]
      exact cutoff_bound ρ hp0 hp1 M hM HM u Hu i (hi.trans hj)
    have HB := local_mul_deriv_bound f (cutoff ρ) u j Hf Hg _ _ (by positivity) (by positivity) Hfb Hgb
    change ‖iteratedDeriv j (omitted f ρ) u‖≤_ at HB
    rw [Real.norm_eq_abs] at HB
    apply HB.trans
    have Hpow : (2:ℝ)^j≤8 := by interval_cases j <;> norm_num
    calc
      _ ≤ 8*ρ^(p+3)*(M*(ρ⁻¹)^3) := by gcongr
      _ = _ := by rw [pow_add]; field_simp [hp0.ne'] <;> ring

#print axioms cutoff_bound
#print axioms omitted_at_zero_outside
#print axioms omitted_rate
end HilbertScaledCutoff
