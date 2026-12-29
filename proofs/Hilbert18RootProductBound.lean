import Hilbert18SinhMidpoint
import Hilbert18SinhProduct
import Hilbert18RootUniqueness
open Finset Set Filter
open scoped BigOperators Topology
namespace Hilbert18RootProductBound
open Hilbert18SinhProduct Hilbert18SinhMidpoint Hilbert18RootUniqueness Hilbert18Statement Hilbert18SortedSpectrum
set_option maxHeartbeats 1500000

noncomputable def scale (α a:ℝ):ℝ:=if α=1/2 then 1 else a

noncomputable def mid (f:ℝ→ℝ) (x d:ℝ):ℝ:= (f x)^2/|f (x-d)*f (x+d)|

theorem mid_mul (f g:ℝ→ℝ) (x d:ℝ):
    mid (fun t=>f t*g t) x d=mid f x d*mid g x d := by
  unfold mid
  rw [mul_pow,show f (x-d)*g (x-d)*(f (x+d)*g (x+d))=(f (x-d)*f (x+d))*(g (x-d)*g (x+d)) by ring,abs_mul]
  ring

theorem mid_prod {ι:Type*} (s:Finset ι) (f:ι→ℝ→ℝ) (x d:ℝ):
    mid (fun t=>∏ i∈s,f i t) x d=∏ i∈s,mid (f i) x d := by
  classical
  induction s using Finset.induction_on with
  | empty=>simp [mid]
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    rw [mid_mul,ih]

theorem mid_const (c x d:ℝ) (hc:c≠0):mid (fun _=>c) x d=1:=by
  unfold mid
  rw [← sq,abs_of_nonneg (sq_nonneg c)]
  exact div_self (pow_ne_zero _ hc)

noncomputable def minus (b t:ℝ):ℝ:=Real.sinh (Real.pi/2*(b-t))
noncomputable def plus (b t:ℝ):ℝ:=Real.sinh (Real.pi/2*(b+t))

theorem minus_mid_ge (b x d:ℝ) (h: b<x-d ∨ x+d<b) (hd:0≤d):
    1≤mid (minus b) x d := by
  unfold mid minus
  have H:0<Real.sinh (Real.pi/2*(b-(x-d)))*Real.sinh (Real.pi/2*(b-(x+d))) := by
    rcases h with h|h
    · exact mul_pos_of_neg_of_neg (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (by linarith))) (Real.sinh_neg_iff.mpr (mul_neg_of_pos_of_neg (by positivity) (by linarith)))
    · exact mul_pos (Real.sinh_pos_iff.mpr (mul_pos (by positivity) (by linarith))) (Real.sinh_pos_iff.mpr (mul_pos (by positivity) (by linarith)))
  have HH:=sinh_ratio_ge_one (Real.pi/2*(b-x)) (Real.pi/2*d)
  rw [show Real.pi/2*(b-x)-Real.pi/2*d=Real.pi/2*(b-(x+d)) by ring,show Real.pi/2*(b-x)+Real.pi/2*d=Real.pi/2*(b-(x-d)) by ring,mul_comm] at HH
  exact HH H

theorem plus_mid_ge (b x d:ℝ) (hb:0<b) (hx:0≤x-d) (hd:0≤d):1≤mid (plus b) x d:=by
  unfold mid plus
  have HH:=sinh_ratio_ge_one (Real.pi/2*(b+x)) (Real.pi/2*d)
  rw [show Real.pi/2*(b+x)-Real.pi/2*d=Real.pi/2*(b+(x-d)) by ring,show Real.pi/2*(b+x)+Real.pi/2*d=Real.pi/2*(b+(x+d)) by ring] at HH
  apply HH
  exact mul_pos (Real.sinh_pos_iff.mpr (mul_pos (by positivity) (by linarith))) (Real.sinh_pos_iff.mpr (mul_pos (by positivity) (by linarith)))

theorem scale_mid_ge (α x d:ℝ) (hx:0<x-d) (hd:0≤d):1≤mid (scale α) x d:=by
  unfold scale
  split_ifs with h
  · simp [mid]
  · exact linear_ratio_ge_one x d (mul_pos hx (by linarith))

theorem exp_mid_ge (L x d:ℝ) (hL:0≤L):1≤mid (fun a=>Real.exp (-L*a^2/2)) x d:=by
  unfold mid
  rw [abs_of_pos (by positivity)]
  exact exp_quadratic_ratio L x d hL

theorem ratio_mid (b x d:ℝ) (hb:0<b):
    mid (sinhRatio b) x d=mid (minus b) x d*mid (plus b) x d := by
  have hc:(Real.sinh (Real.pi/2*b))^2≠0:=pow_ne_zero _ (Real.sinh_pos_iff.mpr (by positivity)).ne'
  have E:(sinhRatio b)=(fun t=>((minus b t)*(plus b t))*((Real.sinh (Real.pi/2*b))^2)⁻¹):=by funext t;unfold sinhRatio minus plus;ring
  rw [E,mid_mul,mid_mul,mid_const _ _ _ (inv_ne_zero hc),mul_one]

theorem ratio_selected (b x d:ℝ) (hb:0<b) (hx:0<x-d) (hd:0≤d) (h: b<x-d ∨ x+d<b) :
    1≤mid (sinhRatio b) x d ∧ mid (minus b) x d≤mid (sinhRatio b) x d := by
  rw [ratio_mid b x d hb]
  have Hm:=minus_mid_ge b x d h hd
  have Hp:=plus_mid_ge b x d hb hx.le hd
  exact ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr Hm) (sub_nonneg.mpr Hp)],by nlinarith [mul_nonneg (sub_nonneg.mpr Hp) (show 0≤mid (minus b) x d by linarith)]⟩

#print axioms mid_mul
#print axioms mid_prod
#print axioms mid_const
#print axioms minus_mid_ge
#print axioms plus_mid_ge
#print axioms scale_mid_ge
#print axioms exp_mid_ge
#print axioms ratio_mid
#print axioms ratio_selected
end Hilbert18RootProductBound
