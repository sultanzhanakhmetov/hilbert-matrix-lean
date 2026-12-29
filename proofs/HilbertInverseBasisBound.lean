import HilbertReciprocalSinc
import HilbertLocalProduct

open Filter Set Finset
open scoped Topology
namespace HilbertInverseBasisBound
open HilbertTransfer HilbertAnalytic HilbertReciprocalSinc HilbertLocalProduct
set_option maxHeartbeats 1000000

theorem reciprocal_uniform5 : ∃ C : ℝ, 0≤C ∧ ∀ m≤5, ∀ h a : ℝ, |h|≤1 → |a*h|≤1 →
    |iteratedDeriv m (fun z => recipSinc (z*h)) a|≤C := by
  choose c hc hbound using scaled_recip_deriv_bound
  let C := ∑ m∈range 6,c m
  refine ⟨C,sum_nonneg (fun m hm => hc m),fun m hm h a hh ha => ?_⟩
  calc
    _ ≤ c m*|h|^m := hbound m h a ha
    _ ≤ c m*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg _) hh) (hc m)
    _ ≤ C := by
      rw [mul_one]
      exact single_le_sum (fun i hi => hc i) (mem_range.mpr (by omega))

noncomputable def trig (d : Bool) (L a : ℝ) : ℝ :=
  if d then L*Real.sinc (a*L) else Real.cos (a*L)

theorem trig_smooth (d : Bool) (L : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (trig d L) := by
  cases d
  · exact Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)
  · exact contDiff_const.mul (sinc_smooth.comp (contDiff_id.mul contDiff_const))

theorem trig_deriv_bound (d : Bool) (L T a : ℝ) (hL : 0≤L) (hT : 1≤T)
    (hLT : L≤T) (m : ℕ) (hm : m≤5) :
    ‖iteratedDeriv m (trig d L) a‖≤T^6 := by
  cases d
  · change ‖iteratedDeriv m (fun z => Real.cos (z*L)) a‖≤T^6
    rw [iterated_scale,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hL]
    calc
      _ ≤ L^m*1 := mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one m (a*L)) (by positivity)
      _ ≤ T^6 := by
        rw [mul_one]
        exact (pow_le_pow_left₀ hL hLT m).trans (pow_le_pow_right₀ hT (by omega))
  · change ‖iteratedDeriv m (fun z => L*Real.sinc (z*L)) a‖≤T^6
    rw [Real.norm_eq_abs]
    exact (sinc_all_frequency_derivatives L hL m a).trans
      ((pow_le_pow_left₀ hL hLT (m+1)).trans (pow_le_pow_right₀ hT (by omega)))

theorem inverse_factor_bound (X : ℝ) (hX : 1≤X) :
    let h := Real.log (1+1/X)
    0<h ∧ h≤1 ∧ Real.sqrt X/h≤4*X*Real.sqrt X ∧ Real.sqrt (X+1)/h≤4*X*Real.sqrt X := by
  let h := Real.log (1+1/X)
  have hp : 0<X := by linarith
  have H := log_step_bounds X hX
  have hh : 0<h := (by positivity : 0<1/(X+1)).trans_le H.1
  have hh1 : h≤1 := H.2.trans ((div_le_iff₀ hp).2 (by simpa using hX))
  have hi : 1/h≤X+1 := by
    apply (div_le_iff₀ hh).2
    have H' := (div_le_iff₀ (show 0<X+1 by positivity)).mp H.1
    nlinarith
  have hs : Real.sqrt (X+1)≤2*Real.sqrt X := by
    have H' := Real.sqrt_le_sqrt (show X+1≤4*X by linarith)
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤4),show Real.sqrt 4=2 by norm_num] at H'
    exact H'
  refine ⟨hh,hh1,?_,?_⟩
  · calc
      _ = Real.sqrt X*(1/h) := by ring
      _ ≤ Real.sqrt X*(X+1) := mul_le_mul_of_nonneg_left hi (Real.sqrt_nonneg _)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show X+1≤4*X by linarith) (Real.sqrt_nonneg X)]
  · calc
      _ = Real.sqrt (X+1)*(1/h) := by ring
      _ ≤ (2*Real.sqrt X)*(X+1) := mul_le_mul hs hi (by positivity) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (show X+1≤2*X by linarith) (show 0≤2*Real.sqrt X by positivity)]

/-- All entries of the inverse two-wave matrix have this form up to sign:
the numerator is the cosine or divided sine at L or L+h. -/
noncomputable def invEntry (d : Bool) (Y h L a : ℝ) :=
  (Real.sqrt Y/h)*(trig d L a*recipSinc (a*h))

theorem invEntry_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ (X : ℝ), X≥1 → ∀ (L : ℝ), L≥0 → ∀ L' ∈ Set.Icc L (L+1), ∀ Y ∈ Set.Icc X (X+1), ∀ a,
      let h := Real.log (1+1/X)
      |a*h|≤1 → ∀ d (m : ℕ), m≤5 →
      |iteratedDeriv m (invEntry d Y h L') a|≤C*X*Real.sqrt X*(1+L)^6 := by
  obtain ⟨C,hC,hR⟩ := reciprocal_uniform5
  refine ⟨128*C,by positivity,?_⟩
  intro X hX L hL L' hL' Y hY a h hA d m hm
  have H := inverse_factor_bound X hX
  have hh : 0<h := H.1
  have hh1 : h≤1 := H.2.1
  have hAbs : |h|≤1 := by rw [abs_of_pos hh]; exact hh1
  have hL'0 : 0≤L' := hL.trans hL'.1
  have hT : 1≤1+L := by linarith
  have hLT : L'≤1+L := by linarith [hL'.2]
  have hF : ContDiffAt ℝ m (trig d L') a := (trig_smooth d L').contDiffAt.of_le (by exact_mod_cast (le_top : (m:ℕ∞)≤⊤))
  have hG : ContDiffAt ℝ m (fun z => recipSinc (z*h)) a := by
    have Hs : ContDiffAt ℝ m recipSinc (a*h) := (recip_smoothAt (a*h) hA).of_le (by exact_mod_cast (le_top : (m:ℕ∞)≤⊤))
    have Hi : ContDiffAt ℝ m (fun z : ℝ => z*h) a := contDiffAt_id.mul contDiffAt_const
    have HH := Hs.comp a Hi
    exact HH
  have HB := local_mul_deriv_bound (trig d L') (fun z => recipSinc (z*h)) a m hF hG
    ((1+L)^6) C (by positivity) hC
    (fun i hi => trig_deriv_bound d L' (1+L) a hL'0 hT hLT i (hi.trans hm))
    (fun i hi => by rw [Real.norm_eq_abs]; exact hR i (hi.trans hm) h a hAbs hA)
  have hscale : Real.sqrt Y/h≤4*X*Real.sqrt X :=
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hY.2) hh.le).trans H.2.2.2
  have hscale0 : 0≤Real.sqrt Y/h := by positivity
  have Hd := iteratedDeriv_const_mul (hF.mul hG) (Real.sqrt Y/h)
  change |iteratedDeriv m (invEntry d Y h L') a|≤_
  unfold invEntry
  rw [Hd,abs_mul,abs_of_nonneg hscale0]
  rw [Real.norm_eq_abs] at HB
  calc
    _ ≤ (4*X*Real.sqrt X)*(2^m*(1+L)^6*C) := mul_le_mul hscale HB (abs_nonneg _) (by positivity)
    _ ≤ (128*C)*X*Real.sqrt X*(1+L)^6 := by
      have Hpow : (2:ℝ)^m≤32 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
      calc
        _ ≤ (4*X*Real.sqrt X)*(32*(1+L)^6*C) := by gcongr
        _ = _ := by ring

#print axioms reciprocal_uniform5
#print axioms trig_deriv_bound
#print axioms inverse_factor_bound
#print axioms invEntry_bound
end HilbertInverseBasisBound
