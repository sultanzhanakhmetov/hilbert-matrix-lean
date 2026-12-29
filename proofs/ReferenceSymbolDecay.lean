import FourierPair
import GreenSmoothSymbol

open Set MeasureTheory
namespace ReferenceSymbolDecay
open FourierIdentity FourierPair PositiveHilbertFactor GreenSmoothSymbol
set_option maxHeartbeats 1000000

theorem exp_tail_square (x : ℝ) (hx : 1≤x) : Real.exp (-Real.pi*x)≤1/x^2 := by
  have hx0 : 0<x := by linarith
  have H := Real.add_one_le_exp (Real.pi*x/2)
  have HP := mul_le_mul_of_nonneg_right Real.one_le_pi_div_two (show 0≤x by linarith)
  have Hx : x≤Real.exp (Real.pi*x/2) := by nlinarith only [H,HP]
  have HH := pow_le_pow_left₀ hx0.le Hx 2
  rw [← Real.exp_nat_mul] at HH
  norm_num at HH
  rw [show 2*(Real.pi*x/2)=Real.pi*x by ring] at HH
  rw [show -Real.pi*x=-(Real.pi*x) by ring, Real.exp_neg,one_div]
  exact (inv_le_inv₀ (Real.exp_pos _) (sq_pos_of_pos hx0)).mpr HH

theorem f_res_bound (a : ℝ) : ∃ C≥0, ∀ x : ℝ, |f a x|≤C*res x := by
  obtain ⟨l,u,hl,HB⟩ := hX_bounds a
  let M := max (1:ℝ) (2*|a|)
  let T := 2*(1+1/l)*(2*(a^2+1/4)+4*Real.cosh (Real.pi*a))
  have hT : 0≤T := by unfold T; positivity
  have Htail (x : ℝ) (hx : M≤x) : |f a x| *(x^2+1/4)≤T := by
    have hx1 : 1≤x := (le_max_left _ _).trans hx
    have hx0 : 0<x := by linarith
    have hxa : 2*|a|≤x := (le_max_right _ _).trans hx
    have Hlog := log_abs_bound (hX a x) l hl (HB x hx0.le).1
    have H := hX_tail_bound a x hx1 hxa
    have HE := exp_tail_square x hx1
    have H1 : |f a x|≤(1+1/l)*((2*(a^2+1/4)+4*Real.cosh (Real.pi*a))/x^2) := by
      unfold f
      refine Hlog.trans (mul_le_mul_of_nonneg_left (H.trans ?_) (by positivity))
      have HH := mul_le_mul_of_nonneg_left HE (show 0≤4*Real.cosh (Real.pi*a) by positivity)
      rw [add_div]
      exact add_le_add_left (by simpa [div_eq_mul_inv] using HH) _
    have H2 : x^2+1/4≤2*x^2 := by nlinarith
    calc
      _ ≤ ((1+1/l)*((2*(a^2+1/4)+4*Real.cosh (Real.pi*a))/x^2))*(2*x^2) :=
        mul_le_mul H1 H2 (by positivity) (by positivity)
      _ = T := by unfold T; field_simp [hx0.ne']
  let g := fun x : ℝ => |f a x| *(x^2+1/4)
  have Hg : Continuous g := (f_continuous a).abs.mul (by fun_prop)
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image (K:=Icc (0:ℝ) M) Hg.continuousOn
  let B := max C T
  refine ⟨B,hT.trans (le_max_right _ _),fun x => ?_⟩
  have Hpos (x : ℝ) (hx : 0≤x) : |f a x| *(x^2+1/4)≤B := by
    by_cases hm : M≤x
    · exact (Htail x hm).trans (le_max_right _ _)
    · exact (hC (mem_image_of_mem g ⟨hx,(lt_of_not_ge hm).le⟩)).trans (le_max_left _ _)
  have Hx := Hpos |x| (abs_nonneg _)
  have E : f a |x|=f a x := by
    by_cases h : 0≤x
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h),f_even]
  rw [E,sq_abs] at Hx
  unfold res
  rw [← div_eq_mul_inv]
  exact (le_div_iff₀ (by positivity : 0<x^2+1/4)).mpr Hx

#print axioms f_res_bound
end ReferenceSymbolDecay
