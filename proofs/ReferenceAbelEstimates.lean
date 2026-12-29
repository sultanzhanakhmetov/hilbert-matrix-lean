import ReferenceEvenKernel
import HilbertStatement

open MeasureTheory Set Filter
open scoped Topology
namespace ReferenceAbelEstimates
open ReferenceEvenKernel
set_option maxHeartbeats 1000000

theorem abs_sub_bound (x y : ℝ) : |x-y|≤|x|+|y| := by
  simpa using abs_sub_le x 0 y

noncomputable def model (δ t : ℝ) := (Real.sqrt (δ^2+t^2))⁻¹

theorem sinh_linear (x : ℝ) (hx : |x|≤1) :
    |Real.sinh x-x|≤|x|^3 := by
  have hp := Real.exp_bound hx (n:=3) (by decide)
  have hn := Real.exp_bound (x := -x) (by simpa using hx) (n:=3) (by decide)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [Real.sinh_eq]
  have he : (Real.exp x-Real.exp (-x))/2-x =
      ((Real.exp x-(1+x+x^2/2))-(Real.exp (-x)-(1-x+x^2/2)))/2 := by ring
  rw [he, abs_div, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  have hp' : |Real.exp x-(1+x+x^2/2)| ≤ |x|^3 * (2/9) := by
    convert hp using 1 <;> ring_nf
  have hn' : |Real.exp (-x)-(1-x+x^2/2)| ≤ |x|^3 * (2/9) := by
    convert hn using 1 <;> ring_nf
  calc
    _ ≤ |Real.exp x-(1+x+x^2/2)|+|Real.exp (-x)-(1-x+x^2/2)| := abs_sub_bound _ _
    _ ≤ _ := by nlinarith [pow_nonneg (abs_nonneg x) 3]

theorem sqrt_lipschitz (δ y t : ℝ) (hy : 0≤y) (ht : 0<t) :
    |Real.sqrt (δ^2+y^2)-Real.sqrt (δ^2+t^2)|≤|y-t| := by
  let A := Real.sqrt (δ^2+y^2)
  let B := Real.sqrt (δ^2+t^2)
  have HA : A^2=δ^2+y^2 := Real.sq_sqrt (by positivity)
  have HB : B^2=δ^2+t^2 := Real.sq_sqrt (by positivity)
  have hA : 0≤A := Real.sqrt_nonneg _
  have hB : 0<B := Real.sqrt_pos.2 (by positivity)
  have hAy : y≤A := by nlinarith [sq_nonneg δ]
  have hBt : t≤B := by nlinarith [sq_nonneg δ]
  have E : (A-B)*(A+B)=(y-t)*(y+t) := by nlinarith only [HA,HB]
  have Eabs := congrArg abs E
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤A+B),abs_of_nonneg (by positivity : 0≤y+t)] at Eabs
  have H := mul_le_mul_of_nonneg_left (add_le_add hAy hBt) (abs_nonneg (y-t))
  rw [← Eabs] at H
  exact le_of_mul_le_mul_right H (by positivity : 0<A+B)

theorem rescaled_sinh_bound (r t : ℝ) (hr0 : 1/2≤r) (hr : r<1) (ht : 0<t) (ht1 : t≤1) :
    |(1+r)*Real.sinh (t/2)-t|≤((1-r)^2+t^2)/2 := by
  have H := sinh_linear (t/2) (by rw [abs_of_nonneg (by linarith : 0≤t/2)]; linarith)
  rw [abs_of_nonneg (by linarith : 0≤t/2)] at H
  have E : (1+r)*Real.sinh (t/2)-t=(1+r)*(Real.sinh (t/2)-t/2)-(1-r)*t/2 := by ring
  rw [E]
  refine (abs_sub_bound _ _).trans ?_
  rw [abs_mul,abs_div,abs_mul,abs_of_nonneg (by linarith : 0≤1+r),abs_of_nonneg (by linarith : 0≤1-r),
    abs_of_pos ht,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have H1 := mul_le_mul_of_nonneg_left H (show 0≤1+r by linarith)
  have H2 : (1+r)*(t/2)^3≤t^2/4 := by
    have HH := mul_le_mul_of_nonneg_right (show 1+r≤2 by linarith) (show 0≤(t/2)^3 by positivity)
    have HHH := mul_le_mul_of_nonneg_left ht1 (sq_nonneg t)
    nlinarith only [HH,HHH]
  nlinarith only [H1,H2,sq_nonneg (1-r-t)]

/-- Uniform bound needed to subtract the singular Abel model. -/
theorem K_model_difference (r t : ℝ) (hr0 : 1/2≤r) (hr : r<1) (ht : 0<t) (ht1 : t≤1) :
    |K r t-model (1-r) t|≤1 := by
  let δ := 1-r
  let y := (1+r)*Real.sinh (t/2)
  let A := Real.sqrt (δ^2+y^2)
  let B := Real.sqrt (δ^2+t^2)
  have hy : t/2≤y := by
    have H := Real.self_le_sinh_iff.mpr (show 0≤t/2 by linarith)
    have H' := mul_le_mul_of_nonneg_left H (show 0≤1+r by linarith)
    have H'' := mul_le_mul_of_nonneg_right (show (1:ℝ)≤1+r by linarith) (show 0≤t/2 by linarith)
    unfold y
    nlinarith only [H',H'']
  have hy0 : 0<y := by linarith
  have HA : A^2=δ^2+y^2 := Real.sq_sqrt (by positivity)
  have HB : B^2=δ^2+t^2 := Real.sq_sqrt (by positivity)
  have hA : 0<A := Real.sqrt_pos.2 (by positivity)
  have hB : 0<B := Real.sqrt_pos.2 (by positivity)
  have HAB : B/2≤A := by
    have Hyy : (t/2)^2≤y^2 := by nlinarith
    nlinarith [sq_nonneg δ]
  have Hdiff : |A-B|≤|y-t| := sqrt_lipschitz δ y t hy0.le ht
  have Hsmall : |y-t|≤(δ^2+t^2)/2 := rescaled_sinh_bound r t hr0 hr ht ht1
  have HM : B^2/2≤A*B := by nlinarith [mul_le_mul_of_nonneg_right HAB hB.le]
  have H : |A-B|≤A*B := by nlinarith only [Hdiff,Hsmall,HB,HM]
  have EK : K r t=A⁻¹ := by
    unfold K A δ y
    congr 2
    ring
  rw [EK,show model (1-r) t=B⁻¹ by rfl,
    show A⁻¹-B⁻¹=(B-A)/(A*B) by field_simp [hA.ne',hB.ne'] <;> ring,
    abs_div,abs_of_pos (mul_pos hA hB),abs_sub_comm]
  exact (div_le_one (mul_pos hA hB)).mpr H

#print axioms sinh_linear
#print axioms sqrt_lipschitz
#print axioms K_model_difference
end ReferenceAbelEstimates
