import ReferenceSymbolSmooth
import HilbertFlatTaylorDerivatives
open Filter Set
open scoped Topology
namespace HilbertWFlat
open ReferenceSymbolAnalytic ReferenceFlatTail ReferenceSymbolSmooth PositiveHilbertFactor GreenSmoothSymbol FourierIdentity HilbertFlatTaylorDerivatives
set_option maxHeartbeats 1000000

noncomputable def beta (a : ℝ) := Real.cosh (Real.pi*a)
noncomputable def C0 (a : ℝ) := a^2+1/4

/-- The reciprocal factor after subtracting the explicitly rational Green contribution. -/
noncomputable def Wspec (a u : ℝ) : ℝ :=
  if u≤0 then 0 else Real.exp (-U a u)-1+C0 a*u

noncomputable def denom (a u : ℝ) := 1+E u^2-2*beta a*E u
noncomputable def flatW (a u : ℝ) := (1-C0 a*u)*(2*beta a*E u)/denom a u

theorem E_nonpos (u : ℝ) (hu : u≤0) : E u=0 := by simp [E,T,hu]

theorem flatW_nonpos (a u : ℝ) (hu : u≤0) : flatW a u=0 := by
  simp [flatW,E_nonpos u hu,denom]

theorem E_Cn (n : ℕ) : ContDiffOn ℝ n E (Iio 1) := T_smooth n 1 0

theorem denom_Cn (a : ℝ) (n : ℕ) : ContDiffOn ℝ n (denom a) (Iio 1) := by
  unfold denom
  exact ((contDiffOn_const.add ((E_Cn n).pow 2)).sub (contDiffOn_const.mul (E_Cn n)))

theorem denom_zero (a : ℝ) : denom a 0=1 := by simp [denom,E_zero]

theorem denom_positive_near (a : ℝ) : ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ u<r, 0<denom a u := by
  have H := (denom_Cn a 1).continuousOn.continuousAt (Iio_mem_nhds (by norm_num : (0:ℝ)<1))
  have Hpos := H.eventually (Ioi_mem_nhds (by rw [denom_zero]; norm_num : 0<denom a 0))
  rw [Metric.eventually_nhds_iff] at Hpos
  obtain ⟨δ,hδ,HD⟩ := Hpos
  let r := min (1/2:ℝ) δ
  refine ⟨r,lt_min (by norm_num) hδ,(min_le_left _ _).trans_lt (by norm_num),?_⟩
  intro u hu
  by_cases h : u≤0
  · simp [denom,E_nonpos u h]
  · have h' : 0<u := lt_of_not_ge h
    exact HD (show dist u 0<δ from by rw [Real.dist_eq,sub_zero,abs_of_pos h']; exact hu.trans_le (min_le_right _ _))

theorem Wspec_flat_eq (a u : ℝ) (ha : 0<a) (hu : u<1) (hd : 0<denom a u) :
    Wspec a u=flatW a u := by
  by_cases h0 : u≤0
  · rw [Wspec,if_pos h0,flatW_nonpos a u h0]
  · have hp : 0<u := lt_of_not_ge h0
    have hy : 0≤yOf u := yOf_nonneg u hp (by linarith)
    have hYpos : 0<hY a (yOf u) := hX_pos _ _
    have H := hY_identity a (yOf u) hy
    have Eu : 1/(yOf u+1/4)=u := by unfold yOf;rw [sub_add_cancel,one_div,inv_inv]
    rw [Eu] at H
    have Hs := sech_exp u hp
    change 2*E u/(1+E u^2)=(Real.cosh (Real.pi*Real.sqrt (yOf u)))⁻¹ at Hs
    have H' : hY a (yOf u)*(1-C0 a*u)=denom a u/(1+E u^2) := by
      unfold denom C0 beta
      rw [H,div_eq_mul_inv,← Hs]
      field_simp [show 1+E u^2≠0 by positivity]
      <;> ring
    unfold Wspec flatW
    rw [if_neg h0,U,if_neg h0,HY_eq a _ ha hy,Real.exp_neg,Real.exp_log hYpos]
    -- Algebraic identity obtained from h* (1-Cu)=denom/(1+E²).
    have Hratio : (hY a (yOf u))⁻¹=(1-C0 a*u)*(1+E u^2)/denom a u := by
      have Hd := H'
      field_simp [show 1+E u^2≠0 by positivity] at Hd
      field_simp [hYpos.ne',hd.ne']
      nlinarith [Hd]
    rw [Hratio]
    apply (eq_div_iff hd.ne').2
    rw [add_mul,sub_mul,div_mul_cancel₀ _ hd.ne']
    unfold denom
    ring

theorem Wspec_flat_near (a : ℝ) (ha : 0<a) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ (∀ n : ℕ, ContDiffOn ℝ n (Wspec a) (Iio r)) ∧
      ∀ u≤0, Wspec a u=0 := by
  obtain ⟨r,hr,hr1,HD⟩ := denom_positive_near a
  refine ⟨r,hr,hr1,?_,fun u hu=>by simp [Wspec,hu]⟩
  intro n
  have HE := (E_Cn n).mono (Iio_subset_Iio hr1.le)
  have Hdn := (denom_Cn a n).mono (Iio_subset_Iio hr1.le)
  have Hnum : ContDiffOn ℝ n (fun u : ℝ => (1-C0 a*u)*(2*beta a*E u)) (Iio r) := by
    exact (contDiffOn_const.sub (contDiffOn_const.mul contDiffOn_id)).mul (contDiffOn_const.mul HE)
  have HF : ContDiffOn ℝ n (flatW a) (Iio r) :=
    Hnum.div Hdn (fun u hu=>(HD u hu).ne')
  apply HF.congr
  intro u hu
  exact Wspec_flat_eq a u ha (hu.trans hr1) (HD u hu)

theorem Wspec_smoothAt (a : ℝ) (ha : 0<a) (m : ℕ) (u : ℝ) (hu : u∈Icc (0:ℝ) 4) :
    ContDiffAt ℝ m (Wspec a) u := by
  obtain ⟨r,hr,hr1,H,_⟩ := Wspec_flat_near a ha
  rcases eq_or_lt_of_le hu.1 with h|h
  · subst u
    exact (H m).contDiffAt (Iio_mem_nhds hr)
  · have HU := U_analytic a u ha h hu.2
    have HH : ContDiffAt ℝ m (fun t=>Real.exp (-U a t)-1+C0 a*t) u :=
      ((HU.contDiffAt.neg.exp).sub contDiffAt_const).add (contDiffAt_const.mul contDiffAt_id)
    apply HH.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with z hz
    simp [Wspec,not_le_of_gt (show 0<z from hz)]

theorem Wspec_C3 (a : ℝ) (ha : 0<a) : ContDiffOn ℝ 3 (Wspec a) (Icc 0 4) :=
  fun u hu=>(Wspec_smoothAt a ha 3 u hu).contDiffWithinAt

theorem Wspec_rate (a : ℝ) (ha : 0<a) (j p : ℕ) :
    ∀ᶠ ρ : ℝ in 𝓝[>] (0:ℝ), ∀ u∈Icc (0:ℝ) ρ, |iteratedDeriv j (Wspec a) u|≤ρ^p := by
  obtain ⟨r,hr,hr1,H,Hz⟩ := Wspec_flat_near a ha
  exact derivative_flat_uniform _ r hr j p (H (p+j)) Hz

theorem Wspec_res (a x : ℝ) (ha : 0<a) :
    Wspec a (res x)=(hX a x)⁻¹-1+C0 a*res x := by
  rw [Wspec,if_neg (not_le_of_gt (res_pos x)),U_res a x ha]
  unfold f
  rw [Real.exp_neg,Real.exp_log (hX_pos a x)]

theorem Wspec_formula (a x : ℝ) (ha : 0<a) (hd : Real.cosh (Real.pi*x)≠beta a) :
    Wspec a (res x)=(x^2-a^2)*beta a/((x^2+1/4)*(Real.cosh (Real.pi*x)-beta a)) := by
  rw [Wspec_res a x ha]
  let A := x^2+1/4
  let B := Real.cosh (Real.pi*x)
  let G := hX a x
  have hA : 0<A := by dsimp [A]; positivity
  have hB : 0<B := Real.cosh_pos _
  have hG : 0<G := hX_pos a x
  have H : G*(x^2-a^2)/A=1-beta a/B := hX_identity a x
  have Hmul : G*(x^2-a^2)*B=A*(B-beta a) := by
    field_simp [hA.ne',hB.ne'] at H
    linear_combination H
  have HD : B-beta a≠0 := sub_ne_zero.mpr hd
  have Hinv : G⁻¹=(x^2-a^2)*B/(A*(B-beta a)) := by
    apply (eq_div_iff (mul_ne_zero hA.ne' HD)).2
    rw [← Hmul]
    calc
      _ = G⁻¹*G*((x^2-a^2)*B) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hG.ne',one_mul]
  change G⁻¹-1+C0 a*A⁻¹=(x^2-a^2)*beta a/(A*(B-beta a))
  rw [Hinv]
  field_simp [hA.ne',HD]
  dsimp [A,C0]
  ring

#print axioms Wspec_flat_eq
#print axioms Wspec_flat_near
#print axioms Wspec_smoothAt
#print axioms Wspec_C3
#print axioms Wspec_rate
#print axioms Wspec_formula
end HilbertWFlat
