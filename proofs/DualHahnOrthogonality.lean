import MassEvaluation
import DualHahnGram
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Set Filter Finset
open scoped BigOperators
namespace DualHahnOrthogonality
open DualHahnCore DualHahnGamma DualHahnBounds MassEvaluation

noncomputable def spectralX (α : ℝ) : Measure ℝ :=
  mu.withDensity (fun x => ENNReal.ofReal (density α x))

noncomputable def spectralY (α : ℝ) : Measure ℝ :=
  Measure.map (fun x : ℝ => x^2) (spectralX α)

theorem density_nonneg (α x : ℝ) : 0≤density α x := by
  unfold density weight
  positivity

theorem density_integrable (α : ℝ) (hα : 1/2≤α) :
    Integrable (density α) mu := by
  unfold density
  exact (base_weight_integrable (α-1/2) (by linarith)).div_const _

theorem density_aeMeasurable (α : ℝ) (hα : 1/2≤α) :
    AEMeasurable (fun x => ENNReal.ofReal (density α x)) mu :=
  (density_integrable α hα).aestronglyMeasurable.aemeasurable.ennreal_ofReal

theorem spectral_integrable_iff (α : ℝ) (hα : 1/2≤α) (f : ℝ → ℝ)
    (hf : Continuous f) :
    Integrable f (spectralY α) ↔ Integrable (fun x => f (x^2)*density α x) mu := by
  unfold spectralY
  rw [integrable_map_measure hf.aestronglyMeasurable (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (spectralX α))]
  unfold spectralX
  rw [integrable_withDensity_iff_integrable_smul₀' (density_aeMeasurable α hα)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (density_nonneg α _),smul_eq_mul,Function.comp_apply,mul_comm]

theorem spectral_integral (α : ℝ) (hα : 1/2≤α) (f : ℝ → ℝ)
    (hf : Continuous f) :
    (∫ y, f y ∂spectralY α) = ∫ x in Ioi (0:ℝ), f (x^2)*density α x := by
  unfold spectralY
  rw [integral_map (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (spectralX α)) hf.aestronglyMeasurable]
  unfold spectralX
  rw [integral_withDensity_eq_integral_toReal_smul₀ (density_aeMeasurable α hα)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (density_nonneg α _),smul_eq_mul,mul_comm]

theorem basis_continuous (α : ℝ) (k : ℕ) :
    Continuous (fun y => basis α y k) := by
  induction k with
  | zero => simpa only [basis] using (continuous_const : Continuous (fun _ : ℝ => (1:ℝ)))
  | succ k ih =>
    simp only [basis]
    exact ((by fun_prop : Continuous (fun y : ℝ => y+((k:ℝ)+1/2)^2)).div_const _).mul ih

theorem q_continuous (α : ℝ) (n : ℕ) : Continuous (fun y => q α y n) := by
  unfold q
  exact continuous_finset_sum _ (fun k _ => continuous_const.mul (basis_continuous α k))

noncomputable def denom (α : ℝ) (k : ℕ) : ℝ :=
  (k.factorial:ℝ)*(∏ m ∈ range k, (α+(m:ℝ)))

theorem denom_pos (α : ℝ) (ha : 0<α) (k : ℕ) : 0<denom α k := by
  unfold denom
  exact mul_pos (by positivity) (prod_pos (fun m _ => by positivity))

theorem basis_weight_eq (α : ℝ) (hα : 1/2≤α) (k : ℕ) (x : ℝ) :
    basis α (x^2) k*density α x =
      weight (1/2+k) (α-1/2) (1/2) x/(denom α k*(2*Real.pi*(Real.Gamma α)^2)) := by
  have ha : 0<α := by linarith
  rw [basis_product α (x^2) ha k,density,weight_shift (1/2) _ _ _ (by norm_num) k]
  have hp : (∏ m ∈ range k, (x^2+((m:ℝ)+1/2)^2)) =
    ∏ m ∈ range k, ((1/2+(m:ℝ))^2+x^2) := by
    apply prod_congr rfl
    intro m hm
    ring
  rw [hp]
  unfold denom
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem spectral_basis (α : ℝ) (hα : 1/2≤α) (k : ℕ) :
    Integrable (fun y => basis α y k) (spectralY α) ∧
      (∫ y, basis α y k ∂spectralY α)=1 := by
  constructor
  · rw [spectral_integrable_iff α hα _ (basis_continuous α k)]
    simp_rw [basis_weight_eq α hα k]
    exact (all_shifted_integrable k (α-1/2) (by linarith)).div_const _
  · rw [spectral_integral α hα _ (basis_continuous α k)]
    exact basis_moments α hα k

theorem spectral_nonneg (α : ℝ) : ∀ᵐ y ∂spectralY α, 0≤y := by
  unfold spectralY
  rw [ae_map_iff (by fun_prop : AEMeasurable (fun x : ℝ => x^2) (spectralX α)) measurableSet_Ici]
  exact ae_of_all _ (fun x => sq_nonneg x)

theorem basis_nonneg (α y : ℝ) (ha : 0<α) (hy : 0≤y) (k : ℕ) :
    0≤basis α y k := by
  rw [basis_product α y ha k]
  positivity

theorem basis_product_le (α y : ℝ) (ha : 0<α) (hy : 0≤y) (k l : ℕ) :
    basis α y k*basis α y l ≤
      (denom α (k+l)/(denom α k*denom α l))*basis α y (k+l) := by
  have hp (n : ℕ) : 0≤∏ m ∈ range n, (y+((m:ℝ)+1/2)^2) :=
    prod_nonneg (fun m _ => by positivity)
  have hprod : (∏ m ∈ range l, (y+((m:ℝ)+1/2)^2)) ≤
      ∏ m ∈ range l, (y+(((k+m:ℕ):ℝ)+1/2)^2) := by
    apply prod_le_prod (fun m _ => by positivity)
    intro m hm
    push_cast
    nlinarith [show (0:ℝ)≤(k:ℝ) by positivity, show (0:ℝ)≤(m:ℝ) by positivity]
  have h := mul_le_mul_of_nonneg_left hprod (hp k)
  rw [← prod_range_add] at h
  let P : ℕ → ℝ := fun n => ∏ m ∈ range n, (y+((m:ℝ)+1/2)^2)
  have H (n : ℕ) : basis α y n = P n/denom α n := basis_product α y ha n
  rw [H k,H l,H (k+l)]
  have hk := denom_pos α ha k
  have hl := denom_pos α ha l
  have hkl := denom_pos α ha (k+l)
  rw [div_mul_div_comm]
  have E : denom α (k+l)/(denom α k*denom α l)*(P (k+l)/denom α (k+l)) =
      P (k+l)/(denom α k*denom α l) := by
    field_simp [hk.ne',hl.ne',hkl.ne'] <;> ring
  rw [E]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem spectral_basis_product_integrable (α : ℝ) (hα : 1/2≤α) (k l : ℕ) :
    Integrable (fun y => basis α y k*basis α y l) (spectralY α) := by
  have ha : 0<α := by linarith
  have H := (spectral_basis α hα (k+l)).1.const_mul
    (denom α (k+l)/(denom α k*denom α l))
  apply Integrable.mono' H ((basis_continuous α k).mul (basis_continuous α l)).aestronglyMeasurable
  filter_upwards [spectral_nonneg α] with y hy
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (basis_nonneg α y ha hy k) (basis_nonneg α y ha hy l))]
  exact basis_product_le α y ha hy k l

theorem spectral_q_product_integrable (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    Integrable (fun y => q α y i*q α y j) (spectralY α) := by
  unfold q
  simp_rw [sum_mul,mul_sum]
  apply integrable_finset_sum
  intro k hk
  apply integrable_finset_sum
  intro l hl
  have H := (spectral_basis_product_integrable α ha k l).const_mul (coeff i k*coeff j l)
  convert H using 1
  funext y
  ring

theorem orthogonality (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    (∫ x in Ioi (0:ℝ), q α (x^2) i*q α (x^2) j*density α x) =
      DualHahnGram.delta i j := by
  rw [← spectral_integral α ha (fun y => q α y i*q α y j) ((q_continuous α i).mul (q_continuous α j))]
  exact DualHahnGram.orthogonality_of_basis_moments (spectralY α) α (by linarith)
    (spectral_basis α ha) (spectral_q_product_integrable α ha) i j

#print axioms spectral_integrable_iff
#print axioms spectral_integral
#print axioms spectral_basis
#print axioms basis_product_le
#print axioms spectral_basis_product_integrable
#print axioms spectral_q_product_integrable
#print axioms orthogonality

end DualHahnOrthogonality
