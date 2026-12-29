import HilbertGeometricSineGeneral
import FourierPositiveFactor
open Complex Set Filter
open scoped Topology
namespace HilbertShiftedCot
open TanhTransform FourierPositiveFactor
set_option maxHeartbeats 1500000

theorem cot_im (u v:ℝ) (hv:0<v):
    (Complex.cot ((u:ℂ)+(v:ℂ)*I)).im=
      -Real.sinh (2*v)/(Real.cosh (2*v)-Real.cos (2*u)) := by
  rw [Complex.cot,Complex.cos_add_mul_I,Complex.sin_add_mul_I]
  simp only [← Complex.ofReal_cos,← Complex.ofReal_sin,← Complex.ofReal_cosh,← Complex.ofReal_sinh,Complex.div_im,Complex.normSq_apply,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,mul_zero,zero_mul,zero_add,add_zero,sub_zero,zero_sub]
  have hs:=Real.sin_sq_add_cos_sq u
  have hh:=Real.cosh_sq_sub_sinh_sq v
  have hv':0<Real.sinh v:=Real.sinh_pos_iff.mpr hv
  have hden:0<(Real.sin u*Real.cosh v)^2+(Real.cos u*Real.sinh v)^2:=by
    by_cases h:Real.sin u=0
    · have hc:Real.cos u≠0:=by intro H;rw [h,H] at hs;norm_num at hs
      positivity
    · have hs':0<(Real.sin u*Real.cosh v)^2:=sq_pos_of_ne_zero (mul_ne_zero h (Real.cosh_pos v).ne')
      nlinarith [sq_nonneg (Real.cos u*Real.sinh v)]
  rw [show 2*v=v+v by ring,Real.sinh_add,Real.cosh_add,Real.cos_two_mul]
  have E:(Real.cosh v*Real.cosh v+Real.sinh v*Real.sinh v)-(2*Real.cos u^2-1)=
      2*((Real.sin u*Real.cosh v)^2+(Real.cos u*Real.sinh v)^2):=by
    nlinarith [congrArg (fun y:ℝ=>y*Real.cosh v^2) hs,congrArg (fun y:ℝ=>y*Real.cos u^2) hh]
  rw [E]
  have Hden : (Real.sin u*Real.cosh v)*(Real.sin u*Real.cosh v)+(Real.cos u*Real.sinh v)*(Real.cos u*Real.sinh v) =
      (Real.sin u*Real.cosh v)^2+(Real.cos u*Real.sinh v)^2:=by ring
  simp only [mul_one]
  rw [Hden]
  rw [← sub_div]
  let D:ℝ:=(Real.sin u*Real.cosh v)^2+(Real.cos u*Real.sinh v)^2
  change _/D= _/(2*D)
  rw [show -(Real.sinh v*Real.cosh v+Real.cosh v*Real.sinh v)/(2*D)=-(Real.sinh v*Real.cosh v)/D by ring]
  congr 1
  linear_combination -(Real.cosh v*Real.sinh v)*hs

theorem shifted_sum (d x:ℝ) (hd:0<d) (hd1:d<1) (hx:0<x):
    Real.pi*Real.sinh (Real.pi*x)/(Real.cosh (Real.pi*x)-Real.cos (Real.pi*d)) =
      2*(S d 2 x+S (2-d) 2 x):=by
  let z:ℂ:=((d/2:ℝ):ℂ)+((x/2:ℝ):ℂ)*I
  have hz:z∈Complex.integerComplement:=by
    rw [Complex.integerComplement.mem_iff]
    rintro ⟨n,hn⟩
    have H:=congrArg Complex.im hn
    simp [z] at H
    linarith
  have H:=cot_series_rep' hz
  have hi:=congrArg Complex.im H
  rw [sub_im,Complex.im_tsum (Summable_cotTerm hz)] at hi
  have E:(Real.pi:ℂ)*z=((Real.pi*d/2:ℝ):ℂ)+((Real.pi*x/2:ℝ):ℂ)*I:=by dsimp [z];push_cast;ring
  rw [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,E,cot_im _ _ (by positivity)] at hi
  have H0:(1/z).im= -2*x/(d^2+x^2):=by
    unfold z
    rw [inv_im_formula]
    field_simp [show d^2+x^2≠0 by positivity]
    <;> ring
  rw [H0] at hi
  have Hn (n:ℕ):(1/(z-(n+1))+1/(z+(n+1))).im=
      -2*(x/((2-d+2*(n:ℝ))^2+x^2)+x/((d+2+2*(n:ℝ))^2+x^2)):=by
    rw [Complex.add_im]
    dsimp [z]
    rw [show ((d/2:ℝ):ℂ)+((x/2:ℝ):ℂ)*I-((n:ℂ)+1)=((d/2-(n+1):ℝ):ℂ)+((x/2:ℝ):ℂ)*I by push_cast;ring,
      show ((d/2:ℝ):ℂ)+((x/2:ℝ):ℂ)*I+((n:ℂ)+1)=((d/2+(n+1):ℝ):ℂ)+((x/2:ℝ):ℂ)*I by push_cast;ring]
    rw [inv_im_formula,inv_im_formula]
    field_simp [show x≠0 from hx.ne']
    <;> ring
  simp_rw [Hn,tsum_mul_left] at hi
  have hs (r:ℝ) (hr:0<r):Summable (fun n:ℕ=>x/((r+2*(n:ℝ))^2+x^2)):=by
    let m:=min r 2
    have hm:0<m:=lt_min hr (by norm_num)
    have HS:Summable (fun n:ℕ=>1/((n:ℝ)+1)^2):=by
      simpa [Real.rpow_two] using (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
    apply Summable.of_nonneg_of_le (fun _=>by positivity) _ (HS.mul_left (x/m^2))
    intro n

    calc
      _ ≤ x/(m*((n:ℝ)+1))^2:=by
        apply div_le_div_of_nonneg_left hx.le (by positivity)
        have H:=mul_le_mul_of_nonneg_right (min_le_right r 2) (show 0≤(n:ℝ) by positivity)
        have HH:m*((n:ℝ)+1)≤r+2*(n:ℝ):=by dsimp [m] at *;nlinarith [min_le_left r 2]
        nlinarith [pow_le_pow_left₀ (show 0≤m*((n:ℝ)+1) by positivity) HH 2]
      _ = _:=by field_simp [hm.ne',show (n:ℝ)+1≠0 by positivity]
  rw [Summable.tsum_add (hs (2-d) (by linarith)) (hs (d+2) (by linarith))] at hi
  have Hsplit: S d 2 x=x/(d^2+x^2)+S (d+2) 2 x:=by
    unfold S
    rw [(hs d hd).tsum_eq_zero_add]
    norm_num
    congr 1
    funext n

    push_cast
    congr 3
    ring
  rw [Hsplit]
  unfold S
  rw [show 2*(Real.pi*x/2)=Real.pi*x by ring,show 2*(Real.pi*d/2)=Real.pi*d by ring] at hi
  linear_combination -hi

#print axioms cot_im
#print axioms shifted_sum
end HilbertShiftedCot
