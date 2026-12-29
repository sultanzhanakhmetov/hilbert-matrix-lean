import HilbertWFlat
import HilbertCriticalSymbol
open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal ComplexConjugate
namespace HilbertCriticalWFlat
open ReferenceSymbolAnalytic ReferenceFlatTail ReferenceSymbolSmooth PositiveHilbertFactor GreenSmoothSymbol FourierIdentity HilbertFlatTaylorDerivatives HilbertWFlat HilbertCriticalSymbol
set_option maxHeartbeats 1500000
theorem Wspec_flat_eq_crit (u : ℝ) (hu : u<1) (hd : 0<denom 0 u) :
    Wspec 0 u=flatW 0 u := by
  by_cases h0 : u≤0
  · rw [Wspec,if_pos h0,flatW_nonpos 0 u h0]
  · have hp : 0<u := lt_of_not_ge h0
    have hy : 0≤yOf u := yOf_nonneg u hp (by linarith)
    have hYpos : 0<hY 0 (yOf u) := hX_pos _ _
    have H := hY_identity 0 (yOf u) hy
    have Eu : 1/(yOf u+1/4)=u := by unfold yOf;rw [sub_add_cancel,one_div,inv_inv]
    rw [Eu] at H
    have Hs := sech_exp u hp
    change 2*E u/(1+E u^2)=(Real.cosh (Real.pi*Real.sqrt (yOf u)))⁻¹ at Hs
    have H' : hY 0 (yOf u)*(1-C0 0*u)=denom 0 u/(1+E u^2) := by
      unfold denom C0 beta
      rw [H,div_eq_mul_inv,← Hs]
      field_simp [show 1+E u^2≠0 by positivity]
      <;> ring
    unfold Wspec flatW
    rw [if_neg h0,U,if_neg h0,HY_eq_zero _ hy,Real.exp_neg,Real.exp_log hYpos]
    -- Algebraic identity obtained from h* (1-Cu)=denom/(1+E²).
    have Hratio : (hY 0 (yOf u))⁻¹=(1-C0 0*u)*(1+E u^2)/denom 0 u := by
      have Hd := H'
      field_simp [show 1+E u^2≠0 by positivity] at Hd
      field_simp [hYpos.ne',hd.ne']
      nlinarith [Hd]
    rw [Hratio]
    apply (eq_div_iff hd.ne').2
    rw [add_mul,sub_mul,div_mul_cancel₀ _ hd.ne']
    unfold denom
    ring


theorem Wspec_flat_near_crit :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ (∀ n : ℕ, ContDiffOn ℝ n (Wspec 0) (Iio r)) ∧
      ∀ u≤0, Wspec 0 u=0 := by
  obtain ⟨r,hr,hr1,HD⟩ := denom_positive_near 0
  refine ⟨r,hr,hr1,?_,fun u hu=>by simp [Wspec,hu]⟩
  intro n
  have HE := (E_Cn n).mono (Iio_subset_Iio hr1.le)
  have Hdn := (denom_Cn 0 n).mono (Iio_subset_Iio hr1.le)
  have Hnum : ContDiffOn ℝ n (fun u : ℝ => (1-C0 0*u)*(2*beta 0*E u)) (Iio r) := by
    exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).mul (contDiffOn_const.mul HE)
  have HF : ContDiffOn ℝ n (flatW 0) (Iio r) :=
    Hnum.div Hdn (fun u hu=>(HD u hu).ne')
  apply HF.congr
  intro u hu
  exact Wspec_flat_eq_crit u (hu.trans hr1) (HD u hu)


theorem Wspec_smoothAt_crit (m : ℕ) (u : ℝ) (hu : u∈Icc (0:ℝ) 4) :
    ContDiffAt ℝ m (Wspec 0) u := by
  obtain ⟨r,hr,hr1,H,_⟩ := Wspec_flat_near_crit
  rcases eq_or_lt_of_le hu.1 with h|h
  · subst u
    exact (H m).contDiffAt (Iio_mem_nhds hr)
  · have HU := U_analytic_zero u h hu.2
    have HH : ContDiffAt ℝ m (fun t=>Real.exp (-U 0 t)-1+C0 0*t) u :=
      ((HU.contDiffAt.neg.exp).sub contDiffAt_const).add (contDiffAt_const.mul contDiffAt_id)
    apply HH.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [Wspec,not_le_of_gt (show 0<z from hz)]


theorem Wspec_C3_crit : ContDiffOn ℝ 3 (Wspec 0) (Icc 0 4) :=
  fun u hu=>(Wspec_smoothAt_crit 3 u hu).contDiffWithinAt


theorem Wspec_rate_crit (j p : ℕ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ), ∀ u∈Icc (0:ℝ) ρ, |iteratedDeriv j (Wspec 0) u|≤ρ^p := by
  obtain ⟨r,hr,hr1,H,Hz⟩ := Wspec_flat_near_crit
  exact derivative_flat_uniform _ r hr j p (H (p+j)) Hz


theorem Wspec_res_crit (x : ℝ) :
    Wspec 0 (res x)=(hX 0 x)⁻¹-1+C0 0*res x := by
  rw [Wspec,if_neg (not_le_of_gt (res_pos x)),U_res_zero x]
  unfold f
  rw [Real.exp_neg,Real.exp_log (hX_pos 0 x)]


theorem Wspec_formula_crit (x : ℝ) (hd : Real.cosh (Real.pi*x)≠beta 0) :
    Wspec 0 (res x)=(x^2-0^2)*beta 0/((x^2+1/4)*(Real.cosh (Real.pi*x)-beta 0)) := by
  rw [Wspec_res_crit x]
  let A := x^2+1/4
  let B := Real.cosh (Real.pi*x)
  let G := hX 0 x
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := Real.cosh_pos _
  have hG : 0<G := hX_pos 0 x
  have H : G*(x^2-0^2)/A=1-beta 0/B := hX_identity 0 x
  have Hmul : G*(x^2-0^2)*B=A*(B-beta 0) := by
    field_simp [hA.ne',hB.ne'] at H
    linear_combination H
  have HD : B-beta 0≠0 := sub_ne_zero.mpr hd
  have Hinv : G⁻¹=(x^2-0^2)*B/(A*(B-beta 0)) := by
    apply (eq_div_iff (mul_ne_zero hA.ne' HD)).2
    rw [← Hmul]
    calc
      _ = G⁻¹*G*((x^2-0^2)*B) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hG.ne',one_mul]
  change G⁻¹-1+C0 0*A⁻¹=(x^2-0^2)*beta 0/(A*(B-beta 0))
  rw [Hinv]
  field_simp [hA.ne',HD]
  dsimp [A,C0]
  ring

#print axioms Wspec_flat_eq_crit
#print axioms Wspec_flat_near_crit
#print axioms Wspec_smoothAt_crit
#print axioms Wspec_C3_crit
#print axioms Wspec_rate_crit
#print axioms Wspec_res_crit
#print axioms Wspec_formula_crit
end HilbertCriticalWFlat
