import HilbertSchmidtAdjoint

open Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace HilbertSchmidtNorm
open HilbertSchmidtCore HilbertSchmidtAdjoint
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*}

noncomputable def hsNorm (b : ι→V) (A : V→L[ℝ] V) : ℝ := Real.sqrt (hsSq b A)

theorem hsNorm_nonneg (b : ι→V) (A : V→L[ℝ] V) : 0≤hsNorm b A := Real.sqrt_nonneg _
theorem hsNorm_sq (b : ι→V) (A : V→L[ℝ] V) : hsNorm b A^2=hsSq b A :=
  Real.sq_sqrt (hsSq_nonneg b A)

noncomputable def columns (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) : lp (fun _ : ι => V) 2 :=
  ⟨fun i => A (b i), (memℓp_gen_iff (by norm_num : 0<(2:ℝ≥0∞).toReal)).mpr (by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hA)⟩

theorem columns_apply (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) (i : ι) : columns b A hA i=A (b i) := rfl

theorem columns_norm (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) :
    ‖columns b A hA‖=hsNorm b A := by
  have H := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (columns b A hA)).tsum_eq
  simp only [ENNReal.toReal_ofNat,Real.rpow_two,columns_apply] at H
  unfold hsNorm hsSq
  rw [H,Real.sqrt_sq (norm_nonneg _)]

theorem hs_zero (b : ι→V) : IsHS b (0:V→L[ℝ] V) := by simpa [IsHS] using (summable_zero : Summable (fun _ : ι => (0:ℝ)))
theorem hsNorm_zero (b : ι→V) : hsNorm b (0:V→L[ℝ] V)=0 := by simp [hsNorm,hsSq]

theorem hs_smul (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) (c : ℝ) : IsHS b (c • A) := by
  unfold IsHS at *
  convert hA.mul_left (‖c‖^2) using 1
  funext i
  rw [ContinuousLinearMap.smul_apply,norm_smul,mul_pow]

theorem hsNorm_smul (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) (c : ℝ) :
    hsNorm b (c • A)=|c| * hsNorm b A := by
  rw [← columns_norm b _ (hs_smul b A hA c),← columns_norm b _ hA]
  have E : columns b (c • A) (hs_smul b A hA c)=c • columns b A hA := by
    apply lp.ext
    funext i
    rfl
  rw [E,norm_smul,Real.norm_eq_abs]

theorem hs_neg (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) : IsHS b (-A) := by
  simpa using hs_smul b A hA (-1)

theorem hs_sub (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) : IsHS b (A-C) := by
  rw [sub_eq_add_neg]
  exact hs_add b A (-C) hA (hs_neg b C hC)

theorem hsNorm_neg (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A) :
    hsNorm b (-A)=hsNorm b A := by simpa using hsNorm_smul b A hA (-1)

theorem hsNorm_add (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) :
    hsNorm b (A+C)≤hsNorm b A+hsNorm b C := by
  rw [← columns_norm b _ (hs_add b A C hA hC),← columns_norm b _ hA,← columns_norm b _ hC]
  have E : columns b (A+C) (hs_add b A C hA hC)=columns b A hA+columns b C hC := by
    apply lp.ext
    funext i
    rfl
  rw [E]
  exact norm_add_le _ _

theorem hsNorm_sub (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) :
    hsNorm b (A-C)≤hsNorm b A+hsNorm b C := by
  rw [sub_eq_add_neg]
  simpa only [hsNorm_neg b C hC] using hsNorm_add b A (-C) hA (hs_neg b C hC)

theorem hsNorm_left (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) :
    hsNorm b (C*A)≤‖C‖*hsNorm b A := by
  unfold hsNorm
  exact (Real.sqrt_le_sqrt (hsSq_left b A C hA)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)])

theorem hsNorm_right (b : HilbertBasis ι ℝ V) (A C : V→L[ℝ] V) (hA : IsHS b A) :
    hsNorm b (A*C)≤‖C‖*hsNorm b A := by
  unfold hsNorm
  exact (Real.sqrt_le_sqrt (hsSq_right b A C hA)).trans_eq (by rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)])

theorem hsNorm_adjoint (b : HilbertBasis ι ℝ V) (A : V→L[ℝ] V) (hA : IsHS b A) :
    hsNorm b A.adjoint=hsNorm b A := by unfold hsNorm; rw [hsSq_adjoint b A hA]

theorem hsNorm_strong_left (b : ι→V) (A : V→L[ℝ] V) (hA : IsHS b A)
    (C : ℕ→V→L[ℝ] V) (K : ℝ) (hK : 0≤K)
    (hC : ∀ n, ‖C n‖≤K) (hstrong : ∀ x, Tendsto (fun n => C n x) atTop (𝓝 0)) :
    Tendsto (fun n => hsNorm b (C n*A)) atTop (𝓝 0) := by
  have HH := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp (hs_strong_left b A hA C K hK hC hstrong)
  simpa [hsNorm,Function.comp_def] using HH

theorem hsNorm_strong_right (b : HilbertBasis ι ℝ V) (A : V→L[ℝ] V) (hA : IsHS b A)
    (C : ℕ→V→L[ℝ] V) (K : ℝ) (hK : 0≤K)
    (hC : ∀ n, ‖C n‖≤K) (hstrong : ∀ x, Tendsto (fun n => (C n).adjoint x) atTop (𝓝 0)) :
    Tendsto (fun n => hsNorm b (A*C n)) atTop (𝓝 0) := by
  have HH := hsNorm_strong_left b A.adjoint (hs_adjoint b A hA) (fun n => (C n).adjoint)
    K hK (fun n => by rw [ContinuousLinearMap.adjoint.norm_map]; exact hC n) hstrong
  apply HH.congr
  intro n
  rw [← hsNorm_adjoint b (A*C n) (hs_right b A (C n) hA)]
  change _=hsNorm b (A.comp (C n)).adjoint
  rw [ContinuousLinearMap.adjoint_comp]
  rfl

#print axioms columns_norm
#print axioms hsNorm_add
#print axioms hsNorm_right
#print axioms hsNorm_strong_right
end HilbertSchmidtNorm
