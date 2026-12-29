import HilbertTaylorQuadratic
import HilbertTheorem11
open Filter Set
open scoped Topology
namespace HilbertCorrectionTaylor
open HilbertTaylorQuadratic
set_option maxHeartbeats 1000000

theorem pow_taylor (κ:ℝ) :
    ∃ M≥0,∀ x∈Icc (-(1/2):ℝ) (1/2),
      |(1+x)^κ-(1+κ*x)|≤M*x^2 := by
  let f:=fun x:ℝ=>(1+x)^κ
  let f1:=fun x:ℝ=>κ*(1+x)^(κ-1)
  let f2:=fun x:ℝ=>κ*(κ-1)*(1+x)^(κ-2)
  have hp (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)):0<1+x:=by linarith [hx.1]
  have Hf (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)) : HasDerivWithinAt f (f1 x) (Icc (-(1/2):ℝ) (1/2)) x := by
    have H:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
    have J:=(Real.hasDerivAt_rpow_const (x:=1+x) (p:=κ) (Or.inl (hp x hx).ne')).comp x H
    simpa [f,f1,mul_comm] using J.hasDerivWithinAt
  have Hf1 (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)) : HasDerivWithinAt f1 (f2 x) (Icc (-(1/2):ℝ) (1/2)) x := by
    have H:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
    have J:=((Real.hasDerivAt_rpow_const (x:=1+x) (p:=κ-1) (Or.inl (hp x hx).ne')).comp x H).const_mul κ
    convert J.hasDerivWithinAt using 1 <;> simp [f1,f2] <;> ring
  have Hc:ContinuousOn f2 (Icc (-(1/2):ℝ) (1/2)) := by
    intro x hx
    have H : ContinuousAt f2 x := ((Real.continuousAt_rpow_const (x:=1+x) (q:=κ-2) (Or.inl (hp x hx).ne')).comp (by fun_prop : ContinuousAt (fun y:ℝ=>1+y) x)).const_mul _
    exact H.continuousWithinAt
  obtain ⟨M,HM⟩:=isCompact_Icc.exists_bound_of_continuousOn Hc
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro x hx
  have H:=taylor_bound f f1 f2 (-(1/2)) (1/2) 0 x |M| (by constructor<;>norm_num) hx (abs_nonneg _) Hf Hf1
    (fun x hx=>(by simpa [Real.norm_eq_abs] using (HM x hx).trans (le_abs_self M)))
  simpa [f,f1] using H

theorem cos_log_taylor (a φ:ℝ) :
    ∀ x∈Icc (-(1/2):ℝ) (1/2),
      |Real.cos (φ+a*Real.log (1+x))-(Real.cos φ-a*Real.sin φ*x)|≤(4*(a^2+|a|))*x^2 := by
  let f:=fun x:ℝ=>Real.cos (φ+a*Real.log (1+x))
  let f1:=fun x:ℝ=> -Real.sin (φ+a*Real.log (1+x))*a/(1+x)
  let f2:=fun x:ℝ=> (-Real.cos (φ+a*Real.log (1+x))*a^2+Real.sin (φ+a*Real.log (1+x))*a)/(1+x)^2
  have hp (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)):0<1+x:=by linarith [hx.1]
  have HD (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)) : HasDerivAt (fun y:ℝ=>φ+a*Real.log (1+y)) (a/(1+x)) x := by
    have H:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
    simpa [div_eq_mul_inv] using (((Real.hasDerivAt_log (hp x hx).ne').comp x H).const_mul a).const_add φ
  have Hf (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)) : HasDerivWithinAt f (f1 x) (Icc (-(1/2):ℝ) (1/2)) x := by
    convert ((Real.hasDerivAt_cos _).comp x (HD x hx)).hasDerivWithinAt using 1 <;> simp [f,f1] <;> ring
  have Hf1 (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)) : HasDerivWithinAt f1 (f2 x) (Icc (-(1/2):ℝ) (1/2)) x := by
    have H:HasDerivAt (fun y:ℝ=>1+y) 1 x:=by simpa using (hasDerivAt_id x).const_add 1
    have J:=((((Real.hasDerivAt_sin _).comp x (HD x hx)).neg.mul_const a).div H (hp x hx).ne')
    convert J.hasDerivWithinAt using 1 <;> simp [f1,f2] <;> field_simp [(hp x hx).ne'] <;> ring
  have H2 (x:ℝ) (hx:x∈Icc (-(1/2):ℝ) (1/2)) : |f2 x|≤4*(a^2+|a|) := by
    unfold f2
    rw [abs_div,abs_of_nonneg (sq_nonneg (1+x))]
    apply (div_le_iff₀ (sq_pos_of_pos (hp x hx))).2
    have H1:=abs_add_le (-Real.cos (φ+a*Real.log (1+x))*a^2) (Real.sin (φ+a*Real.log (1+x))*a)
    simp only [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg a)] at H1
    have Hc:=mul_le_mul_of_nonneg_right (Real.abs_cos_le_one (φ+a*Real.log (1+x))) (sq_nonneg a)
    have Hs:=mul_le_mul_of_nonneg_right (Real.abs_sin_le_one (φ+a*Real.log (1+x))) (abs_nonneg a)
    have Hx:1≤4*(1+x)^2:=by nlinarith [hx.1,sq_nonneg (x+1/2)]
    calc
      _ ≤ a^2+|a| := by linarith
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right Hx (show 0≤a^2+|a| by positivity)]
  intro x hx
  have H:=taylor_bound f f1 f2 (-(1/2)) (1/2) 0 x (4*(a^2+|a|)) (by constructor<;>norm_num) hx (by positivity) Hf Hf1 H2
  simpa [f,f1,sub_eq_add_neg,mul_comm a] using H

#print axioms pow_taylor
#print axioms cos_log_taylor
end HilbertCorrectionTaylor
