import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Tactic
open Filter Set Finset
open scoped Topology ENNReal InnerProductSpace
namespace HilbertSchurTest
set_option maxHeartbeats 1000000

abbrev Seq := lp (fun _ : ℕ => ℝ) 2
noncomputable def entry (A : Seq→L[ℝ] Seq) (i j : ℕ) : ℝ := A (lp.single 2 j (1:ℝ)) i

theorem row_cauchy (a x w : ℕ→ℝ) (v : ℝ) (S : Finset ℕ)
    (hv : 0<v) (hw : ∀ j, 0<w j) :
    (∑ j∈S,a j*x j)^2≤
      (∑ j∈S,|a j| *(w j/v))*(∑ j∈S,|a j| *(v/w j)*(x j)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S
  · intro j hj; have := hw j; positivity
  · intro j hj; have := hw j; positivity
  · intro j hj
    rw [mul_pow]
    have E : |a j| *(w j/v)*(|a j| *(v/w j)*(x j)^2)=(|a j|)^2*(x j)^2 := by
      field_simp [hv.ne',(hw j).ne']
    rw [E,sq_abs]

theorem schur_bound (A : Seq→L[ℝ] Seq) (w : ℕ→ℝ) (M : ℝ)
    (hM : 0≤M) (hw : ∀ j,0<w j)
    (hrow : ∀ i : ℕ, ∀ S : Finset ℕ, (∑ j∈S, |entry A i j| *(w j/w i))≤M)
    (hcol : ∀ j : ℕ, ∀ S : Finset ℕ, (∑ i∈S, |entry A i j| *(w i/w j))≤M) :
    ‖A‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  let P := fun N : ℕ => ∑ j∈range N,lp.single 2 j (x j)
  have HP : Tendsto P atTop (𝓝 x) :=
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞)≠⊤) x).tendsto_sum_nat
  have HPA : Tendsto (fun N => A (P N)) atTop (𝓝 (A x)) :=
    A.continuous.continuousAt.tendsto.comp HP
  have HN : Tendsto (fun N => ‖A (P N)‖) atTop (𝓝 ‖A x‖) := HPA.norm
  apply le_of_tendsto_of_tendsto' HN tendsto_const_nhds
  intro N
  have Hentry (i : ℕ) : A (P N) i=∑ j∈range N,entry A i j*x j := by
    unfold P
    rw [map_sum,lp.coeFn_sum,Finset.sum_apply]
    apply sum_congr rfl
    intro j hj
    have E : lp.single (E:=fun _ : ℕ => ℝ) 2 j (x j)=(x j) • lp.single 2 j (1:ℝ) := by rw [← lp.single_smul];simp
    rw [E,map_smul]
    change x j*entry A i j=_
    ring
  have Hsquare (i : ℕ) : (A (P N) i)^2≤M*∑ j∈range N,|entry A i j| *(w i/w j)*(x j)^2 := by
    rw [Hentry]
    apply (row_cauchy _ _ w (w i) (range N) (hw i) hw).trans
    exact mul_le_mul_of_nonneg_right (hrow i _) (sum_nonneg (fun j hj=>by have := hw i; have := hw j; positivity))
  have Hsum (n : ℕ) : (∑ i∈range n,(A (P N) i)^2)≤M^2*‖x‖^2 := by
    calc
      _ ≤ ∑ i∈range n,M*∑ j∈range N,|entry A i j| *(w i/w j)*(x j)^2 :=
        sum_le_sum (fun i _=>Hsquare i)
      _ = M*∑ j∈range N,(∑ i∈range n,|entry A i j| *(w i/w j))*(x j)^2 := by
        rw [← mul_sum,sum_comm]
        simp_rw [sum_mul]
      _ ≤ M*∑ j∈range N,M*(x j)^2 := by
        apply mul_le_mul_of_nonneg_left _ hM
        exact sum_le_sum (fun j _=>mul_le_mul_of_nonneg_right (hcol j _) (sq_nonneg _))
      _ = M^2*∑ j∈range N,(x j)^2 := by rw [← mul_sum]; ring
      _ ≤ M^2*‖x‖^2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        have Hx := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x)
        have HH : HasSum (fun j : ℕ => (x j)^2) (‖x‖^2) := by
          simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using Hx
        rw [← HH.tsum_eq]
        exact HH.summable.sum_le_tsum _ (fun j hj=>sq_nonneg _)
  have HA := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) (A (P N)))
  have HH : HasSum (fun i : ℕ => (A (P N) i)^2) (‖A (P N)‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using HA
  have HE : ‖A (P N)‖^2≤M^2*‖x‖^2 := le_of_tendsto_of_tendsto' HH.tendsto_sum_nat tendsto_const_nhds Hsum
  nlinarith [norm_nonneg (A (P N)),mul_nonneg hM (norm_nonneg x)]

#print axioms row_cauchy
#print axioms schur_bound
end HilbertSchurTest
