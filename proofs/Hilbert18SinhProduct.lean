import Hilbert18SortedSpectrum
open Matrix Finset
namespace Hilbert18SinhProduct
open Hilbert18Statement Hilbert18SortedSpectrum Hilbert18RelativeThreshold

theorem cosh_difference (x y : ℝ) :
    Real.cosh x-Real.cosh y =
      2*Real.sinh ((x-y)/2)*Real.sinh ((x+y)/2) := by
  have Hx : x=(x+y)/2+(x-y)/2 := by ring
  have Hy : y=(x+y)/2-(x-y)/2 := by ring
  conv_lhs => rw [Hx,Hy,Real.cosh_add,Real.cosh_sub]
  ring

noncomputable def sinhRatio (b a : ℝ) : ℝ :=
  Real.sinh (Real.pi/2*(b-a))*Real.sinh (Real.pi/2*(b+a)) /
    (Real.sinh (Real.pi/2*b))^2

theorem ratio_identity (lam a : ℝ) (hl : 0<lam) (hp : lam<Real.pi) :
    1-Real.cosh (Real.pi*a)/Real.pi*lam =
      (1-(1/Real.pi)*lam)*sinhRatio (freq lam) a := by
  let b:=freq lam
  have hb : 0<b := freq_pos lam hl hp
  have hc : Real.cosh (Real.pi*b) = Real.pi/lam := cosh_freq lam hl hp
  have Hdiff := cosh_difference (Real.pi*b) (Real.pi*a)
  have Hzero := cosh_difference (Real.pi*b) 0
  rw [Real.cosh_zero, sub_zero,add_zero] at Hzero
  have harg : (Real.pi*b-Real.pi*a)/2=Real.pi/2*(b-a) := by ring
  have harg2 : (Real.pi*b+Real.pi*a)/2=Real.pi/2*(b+a) := by ring
  have harg0 : Real.pi*b/2=Real.pi/2*b := by ring
  rw [harg,harg2,hc] at Hdiff
  rw [harg0,hc] at Hzero
  have hs : Real.sinh (Real.pi/2*b) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by positivity))
  unfold sinhRatio
  change 1-Real.cosh (Real.pi*a)/Real.pi*lam =
    (1-(1/Real.pi)*lam) * (Real.sinh (Real.pi/2*(b-a))*Real.sinh (Real.pi/2*(b+a))/(Real.sinh (Real.pi/2*b))^2)
  field_simp [Real.pi_ne_zero,hl.ne',hs] at Hdiff Hzero ⊢
  rw [Hdiff, Hzero]
  ring

theorem sinh_det_product (n : ℕ) (α a : ℝ) (ha : 1/2≤α) :
    HilbertStatement.detHilbert n α (Real.cosh (Real.pi*a)) =
      HilbertStatement.detHilbert n α 1 *
        ∏ i : Fin (Fintype.card (Fin n)), sinhRatio (freq (lambda n α i)) a := by
  rw [sorted_det_product,sorted_det_product,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  have H := sorted_bounds n α ha i
  exact ratio_identity _ _ H.1 H.2

#print axioms cosh_difference
#print axioms ratio_identity
#print axioms sinh_det_product
end Hilbert18SinhProduct
