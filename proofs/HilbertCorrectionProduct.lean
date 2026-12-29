import HilbertCorrectionTaylor
open Filter Set
open scoped Topology
namespace HilbertCorrectionProduct
open HilbertCorrectionTaylor
set_option maxHeartbeats 1000000

theorem product_taylor (κ a:ℝ) :
    ∃ M≥0,∀ φ x:ℝ,x∈Icc (-(1/2):ℝ) (1/2) →
      |(1+x)^κ*Real.cos (φ+a*Real.log (1+x))-
      (Real.cos φ+x*(κ*Real.cos φ-a*Real.sin φ))|≤M*x^2 := by
  obtain ⟨P,hP,HP⟩:=pow_taylor κ
  let Q:=4*(a^2+|a|)
  let M:=P+(1+|κ|)*Q+|κ*a|
  refine ⟨M,by dsimp [M,Q];positivity,?_⟩
  intro φ x hx
  let c:=Real.cos φ
  let s:=Real.sin φ
  let p:=(1+x)^κ
  let q:=Real.cos (φ+a*Real.log (1+x))
  have hx1:|x|≤1:=by rw [abs_le];constructor<;>linarith [hx.1,hx.2]
  have HL:|1+κ*x|≤1+|κ|:=by
    calc
      _ ≤ |(1:ℝ)|+|κ*x|:=abs_add_le _ _
      _ ≤ _ := by rw [abs_one,abs_mul];gcongr;exact mul_le_of_le_one_right (abs_nonneg κ) hx1
  have H1:|p-(1+κ*x)|≤P*x^2:=HP x hx
  have H2:|q-(c-a*s*x)|≤Q*x^2:=cos_log_taylor a φ x hx
  have H3:|(p-(1+κ*x))*q|≤P*x^2:=by
    rw [abs_mul]
    exact (mul_le_mul H1 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have H4:|(1+κ*x)*(q-(c-a*s*x))|≤(1+|κ|)*Q*x^2:=by
    rw [abs_mul]
    exact (mul_le_mul HL H2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have H5:|-(κ*a)*s*x^2|≤|κ*a| * x^2:=by
    calc
      _ = |κ*a| * |s| * x^2 := by simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg x)]
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (abs_nonneg (κ*a))).trans_eq (mul_one _)) (sq_nonneg x)
  change |p*q-(c+x*(κ*c-a*s))|≤M*x^2
  rw [show p*q-(c+x*(κ*c-a*s))=(p-(1+κ*x))*q+(1+κ*x)*(q-(c-a*s*x))+(-(κ*a)*s*x^2) by ring]
  calc
    _ ≤ |(p-(1+κ*x))*q+(1+κ*x)*(q-(c-a*s*x))|+|-(κ*a)*s*x^2|:=abs_add_le _ _
    _ ≤ |(p-(1+κ*x))*q|+|(1+κ*x)*(q-(c-a*s*x))|+|-(κ*a)*s*x^2|:=add_le_add_right (abs_add_le _ _) _
    _ ≤ _ := by dsimp [M];nlinarith

theorem power_bound (κ:ℝ) :
    ∃ P≥0,∀ x∈Icc (-(1/2):ℝ) (1/2),|(1+x)^κ|≤P := by
  obtain ⟨M,hM,H⟩:=pow_taylor κ
  refine ⟨1+|κ|+M,by positivity,?_⟩
  intro x hx
  have hx1:|x|≤1:=by rw [abs_le];constructor<;>linarith [hx.1,hx.2]
  have hx2:x^2≤1:=by nlinarith [hx.1,hx.2]
  have Habs:|1+κ*x|≤1+|κ|:=by
    calc
      _ ≤ |(1:ℝ)|+|κ*x|:=abs_add_le _ _
      _ ≤ _ := by rw [abs_one,abs_mul];gcongr;exact mul_le_of_le_one_right (abs_nonneg κ) hx1
  calc
    _ = |((1+x)^κ-(1+κ*x))+(1+κ*x)|:=by ring_nf
    _ ≤ |(1+x)^κ-(1+κ*x)|+|1+κ*x|:=abs_add_le _ _
    _ ≤ _ := by nlinarith [H x hx,mul_le_mul_of_nonneg_left hx2 hM]

#print axioms product_taylor
#print axioms power_bound
end HilbertCorrectionProduct
