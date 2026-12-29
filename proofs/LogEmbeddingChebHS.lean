import LogEmbeddingChebFull
import HilbertSchmidtSums

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingChebHS
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingFunctional LogEmbeddingChebFull LogEmbeddingCommutator
open GreenChebyshev ChebyshevDifference ChebyshevCommutator
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNorm HilbertSchmidtConvergence HilbertSchmidtSums
set_option maxHeartbeats 1000000

noncomputable def Xn (α : ℝ) (ha : 1/2≤α) (n : ℕ) : H→L[ℝ] H := lift n (X α ha)

theorem comm_T_formula (A : H→L[ℝ] H) (m : ℕ) :
    LogEmbeddingCommutator.comm (T A (m+1)) =
      U A m*LogEmbeddingCommutator.comm A+
        (2:ℝ) • ∑ j∈Finset.range m,U A (m-1-j)*LogEmbeddingCommutator.comm A*T A (j+1) := by
  have H' := d_T LogEmbeddingHalfline.negProj A m
  simpa [ChebyshevCommutator.d,LogEmbeddingCommutator.comm,mix,two_mul,two_smul] using H'

theorem T_mix_HSConv (α : ℝ) (ha : 0≤α+1) (hα : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H)
    (m j : ℕ) :
    HSConv b
      (fun n => U (Xn α hα n) (m-1-j)*LogEmbeddingCommutator.comm (Xn α hα n)*T (Xn α hα n) (j+1))
      (U (Xlim α hα) (m-1-j)*LogEmbeddingCommutator.comm (Xlim α hα)*T (Xlim α hα) (j+1)) := by
  have HX := comm_X_HSConv α hα b
  have H1 := HX.mul_left (C:=fun n => U (Xn α hα n) (m-1-j)) (((m-1-j:ℕ):ℝ)+3)
    (by positivity) (fun n => Ufull_norm α hα n _) (Ufull_strong α hα _)
  exact H1.mul_right (C:=fun n => T (Xn α hα n) (j+1)) 3 (by norm_num)
    (fun n => Tfull_norm α hα n _) (fun x => by simpa only [Xn,Tfull_adjoint,Tlim_adjoint] using Tfull_strong α hα (j+1) x)

theorem comm_T_HSConv (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) (m : ℕ) :
    HSConv b (fun n => LogEmbeddingCommutator.comm (lift n (T (X α ha) m)))
      (LogEmbeddingCommutator.comm (T (Xlim α ha) m)) := by
  cases m with
  | zero =>
    simpa [T,lift_one,comm_P,comm_one] using HSConv.const (b:ι→H) (0:H→L[ℝ] H) (hs_zero b)
  | succ m =>
    simp_rw [← comm_T_full]
    simp_rw [comm_T_formula]
    have HX := comm_X_HSConv α ha b
    have H1 := HX.mul_left (C:=fun n => U (Xn α ha n) m) ((m:ℝ)+3)
      (by positivity) (fun n => Ufull_norm α ha n _) (Ufull_strong α ha m)
    have H2 := HSConv.finset_sum (b:ι→H) (Finset.range m)
      (fun j n => U (Xn α ha n) (m-1-j)*LogEmbeddingCommutator.comm (Xn α ha n)*T (Xn α ha n) (j+1))
      (fun j => U (Xlim α ha) (m-1-j)*LogEmbeddingCommutator.comm (Xlim α ha)*T (Xlim α ha) (j+1))
      (fun j hj => T_mix_HSConv α (by linarith) ha b m j)
    exact H1.add (H2.smul 2)

theorem comm_T_bound (α : ℝ) (ha : 1/2≤α) {ι : Type*} (b : HilbertBasis ι ℝ H) :
    ∃ C≥0, ∀ n m : ℕ, hsNorm b (LogEmbeddingCommutator.comm (lift n (T (X α ha) (m+1))))≤C*((m:ℝ)+1)^2 := by
  obtain ⟨M,hM,HM⟩ := HilbertSchmidtSums.HSConv.uniform_bound (comm_X_HSConv α ha b)
  refine ⟨30*M,by positivity,fun n m => ?_⟩
  let A := Xn α ha n
  let D := LogEmbeddingCommutator.comm A
  let W := fun j : ℕ => U A (m-1-j)*D*T A (j+1)
  have HD : IsHS b D := (comm_X_HSConv α ha b).term n
  have H1 := hs_left b D (U A m) HD
  have H2 (j : ℕ) : IsHS b (W j) := hs_right b _ _ (hs_left b D _ HD)
  have HB1 : hsNorm b (U A m*D)≤((m:ℝ)+3)*M := by
    refine (hsNorm_left b D _ HD).trans ?_
    exact mul_le_mul (Ufull_norm α ha n m) (HM n) (hsNorm_nonneg _ _) (by positivity)
  have HB2 (j : ℕ) (hj : j∈Finset.range m) : hsNorm b (W j)≤3*(((m:ℝ)+3)*M) := by
    have H := hsNorm_right b (U A (m-1-j)*D) (T A (j+1)) (hs_left b D _ HD)
    have H' := hsNorm_left b D (U A (m-1-j)) HD
    have H'' : hsNorm b (U A (m-1-j)*D)≤((m:ℝ)+3)*M := by
      refine H'.trans ?_
      apply mul_le_mul _ (HM n) (hsNorm_nonneg _ _) (by positivity)
      have HN : ((m-1-j:ℕ):ℝ)≤m := by exact_mod_cast (by omega : m-1-j≤m)
      exact (Ufull_norm α ha n (m-1-j)).trans (by linarith)
    exact H.trans (mul_le_mul (Tfull_norm α ha n (j+1)) H'' (hsNorm_nonneg _ _) (by norm_num))
  have Hsum : IsHS b (∑ j∈Finset.range m,W j) := hs_finset_sum b _ _ (fun j _ => H2 j)
  have HsumB := (hsNorm_finset_sum b (Finset.range m) W (fun j _ => H2 j)).trans (Finset.sum_le_sum HB2)
  have HsumB' : hsNorm b (∑ j∈Finset.range m,W j)≤(m:ℝ)*(3*(((m:ℝ)+3)*M)) := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using HsumB
  rw [← comm_T_full,comm_T_formula]
  change hsNorm b (U A m*D+(2:ℝ) • (∑ j∈Finset.range m,W j))≤_
  refine (hsNorm_add b _ _ H1 (hs_smul b _ Hsum 2)).trans ?_
  rw [hsNorm_smul b _ Hsum,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have H' := mul_le_mul_of_nonneg_left HsumB' (show (0:ℝ)≤2 by norm_num)
  have H'' := add_le_add HB1 H'
  refine H''.trans ?_
  nlinarith [mul_nonneg hM (sq_nonneg (m:ℝ)),mul_nonneg hM (Nat.cast_nonneg (α:=ℝ) m)]

#print axioms comm_T_formula
#print axioms comm_T_HSConv
#print axioms comm_T_bound
end LogEmbeddingChebHS
