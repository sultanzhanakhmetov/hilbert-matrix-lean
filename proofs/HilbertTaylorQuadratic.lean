import Mathlib.Analysis.Calculus.MeanValue
open Filter Set
open scoped Topology
namespace HilbertTaylorQuadratic
set_option maxHeartbeats 1000000

theorem taylor_bound (f f1 f2 : ℝ→ℝ) (L R c z M : ℝ)
    (hc : c∈Icc L R) (hz : z∈Icc L R) (hM : 0≤M)
    (Hf : ∀ x∈Icc L R,HasDerivWithinAt f (f1 x) (Icc L R) x)
    (Hf1 : ∀ x∈Icc L R,HasDerivWithinAt f1 (f2 x) (Icc L R) x)
    (H2 : ∀ x∈Icc L R,|f2 x|≤M) :
    |f z-(f c+f1 c*(z-c))|≤M*(z-c)^2 := by
  have Hdiff (x : ℝ) (hx : x∈Icc L R) : |f1 x-f1 c|≤M*|x-c| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc L R).norm_image_sub_le_of_norm_hasDerivWithin_le Hf1
      (fun x hx=>by simpa only [Real.norm_eq_abs] using H2 x hx) hc hx
  let S := Icc (min c z) (max c z)
  have hS : S⊆Icc L R := by
    apply Icc_subset_Icc
    · exact le_min hc.1 hz.1
    · exact max_le hc.2 hz.2
  have hcs : c∈S := ⟨min_le_left _ _,le_max_left _ _⟩
  have hzs : z∈S := ⟨min_le_right _ _,le_max_right _ _⟩
  have Habs (x:ℝ) (hx:x∈S) : |x-c|≤|z-c| := by
    rcases le_total c z with h|h
    · dsimp [S] at hx
      rw [min_eq_left h,max_eq_right h] at hx
      rw [abs_of_nonneg (sub_nonneg.mpr hx.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [hx.2]
    · dsimp [S] at hx
      rw [min_eq_right h,max_eq_left h] at hx
      rw [abs_of_nonpos (sub_nonpos.mpr hx.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [hx.1]
  let g := fun x:ℝ=>f x-(f c+f1 c*(x-c))
  have Hg (x:ℝ) (hx:x∈S) : HasDerivWithinAt g (f1 x-f1 c) S x := by
    have H := (Hf x (hS hx)).mono hS
    have K := (((hasDerivWithinAt_id x S).sub_const c).const_mul (f1 c)).const_add (f c)
    simpa only [mul_one] using H.sub K
  have Hb (x:ℝ) (hx:x∈S) : ‖f1 x-f1 c‖≤M*|z-c| := by
    rw [Real.norm_eq_abs]
    exact (Hdiff x (hS hx)).trans (mul_le_mul_of_nonneg_left (Habs x hx) hM)
  have J := (convex_Icc (min c z) (max c z)).norm_image_sub_le_of_norm_hasDerivWithin_le Hg Hb hcs hzs
  have Eg : g c=0 := by simp [g]
  rw [Eg,sub_zero,Real.norm_eq_abs,Real.norm_eq_abs] at J
  change |g z|≤M*(z-c)^2
  exact J.trans_eq (by rw [mul_assoc,← sq, sq_abs])

#print axioms taylor_bound
end HilbertTaylorQuadratic
