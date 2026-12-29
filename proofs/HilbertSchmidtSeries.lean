import HilbertSchmidtSums

open Filter Set
open scoped Topology InnerProductSpace ENNReal
namespace HilbertSchmidtSeries
open HilbertSchmidtCore HilbertSchmidtNorm HilbertSchmidtConvergence
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*}

noncomputable def coordinate (i : ι) : lp (fun _ : ι => V) 2 →L[ℝ] V :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) x i)

theorem columns_sub (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) :
    columns b (A-C) (hs_sub b A C hA hC)=columns b A hA-columns b C hC := by
  apply lp.ext
  funext i
  rfl

theorem columns_dist (b : ι→V) (A C : V→L[ℝ] V) (hA : IsHS b A) (hC : IsHS b C) :
    ‖columns b A hA-columns b C hC‖=hsNorm b (A-C) := by
  rw [← columns_sub b A C hA hC,columns_norm]

theorem hs_series (b : ι→V) (A : ℕ→V→L[ℝ] V) (hA : Summable A) (hHS : ∀ m, IsHS b (A m))
    (D : ℕ→ℝ) (hD : Summable D) (hBD : ∀ m, hsNorm b (A m)≤D m) :
    IsHS b (∑' m,A m) := by
  have HS : Summable (fun m => columns b (A m) (hHS m)) :=
    Summable.of_norm_bounded hD (fun m => by rw [columns_norm]; exact hBD m)
  let z := ∑' m, columns b (A m) (hHS m)
  have E (i : ι) : z i=(∑' m,A m) (b i) := by
    have H1 := ((coordinate i).hasSum HS.hasSum).tsum_eq
    change (∑' m, A m (b i))=z i at H1
    have H2 := ((ContinuousLinearMap.apply ℝ V (b i)).hasSum hA.hasSum).tsum_eq
    change (∑' m, A m (b i))=(∑' m,A m) (b i) at H2
    exact H1.symm.trans H2
  unfold IsHS
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,E] using
    (lp.memℓp z).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)

theorem columns_series (b : ι→V) (A : ℕ→V→L[ℝ] V) (hA : Summable A) (hHS : ∀ m, IsHS b (A m))
    (D : ℕ→ℝ) (hD : Summable D) (hBD : ∀ m, hsNorm b (A m)≤D m) :
    columns b (∑' m,A m) (hs_series b A hA hHS D hD hBD)=∑' m, columns b (A m) (hHS m) := by
  apply lp.ext
  funext i
  have HS : Summable (fun m => columns b (A m) (hHS m)) :=
    Summable.of_norm_bounded hD (fun m => by rw [columns_norm]; exact hBD m)
  have H1 := ((coordinate i).hasSum HS.hasSum).tsum_eq
  change (∑' m, A m (b i))=(∑' m, columns b (A m) (hHS m)) i at H1
  have H2 := ((ContinuousLinearMap.apply ℝ V (b i)).hasSum hA.hasSum).tsum_eq
  change (∑' m, A m (b i))=(∑' m,A m) (b i) at H2
  exact H2.symm.trans H1

theorem HSConv.series (b : ι→V) (A : ℕ→ℕ→V→L[ℝ] V) (a : ℕ→V→L[ℝ] V)
    (hA : ∀ n, Summable (A n)) (ha : Summable a) (hHS : ∀ m, HSConv b (fun n => A n m) (a m))
    (D : ℕ→ℝ) (hD : Summable D) (hBD : ∀ n m, hsNorm b (A n m)≤D m) :
    HSConv b (fun n => ∑' m,A n m) (∑' m,a m) := by
  have Hconv (m : ℕ) : Tendsto (fun n => columns b (A n m) ((hHS m).term n)) atTop
      (𝓝 (columns b (a m) (hHS m).limit)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [columns_dist]
    exact (hHS m).conv
  have hdlim (m : ℕ) : hsNorm b (a m)≤D m := by
    rw [← columns_norm b _ (hHS m).limit]
    apply le_of_tendsto (Hconv m).norm
    filter_upwards with n
    rw [columns_norm]
    exact hBD n m
  let hterm := fun n => hs_series b (A n) (hA n) (fun m => (hHS m).term n) D hD (hBD n)
  let hlim := hs_series b a ha (fun m => (hHS m).limit) D hD hdlim
  refine ⟨hterm,hlim,?_⟩
  have H := tendsto_tsum_of_dominated_convergence (𝓕:=atTop) hD Hconv (Eventually.of_forall (fun n m => by rw [columns_norm]; exact hBD n m))
  have H1 (n : ℕ) := columns_series b (A n) (hA n) (fun m => (hHS m).term n) D hD (hBD n)
  have H2 := columns_series b a ha (fun m => (hHS m).limit) D hD hdlim
  change Tendsto (fun n => ∑' m, columns b (A n m) ((hHS m).term n)) atTop
    (𝓝 (∑' m, columns b (a m) (hHS m).limit)) at H
  simp_rw [← H1,← H2] at H
  rw [tendsto_iff_norm_sub_tendsto_zero] at H
  simp_rw [columns_dist] at H
  exact H

#print axioms hs_series
#print axioms columns_series
#print axioms HSConv.series
end HilbertSchmidtSeries
