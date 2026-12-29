import HilbertUnclippedWeight
import HilbertWOmittedScale
import HilbertTailCompression
import HilbertTailSchurEstimate
open Filter Set
open scoped Topology ENNReal
namespace HilbertOmittedUnclipped
open HilbertUnclippedWeight HilbertWeightConjugation HilbertBoundedDiagonal HilbertSchurTest
  HilbertWOmittedScale HilbertWOmittedBound HilbertTailCompression GreenSmoothFunctional
set_option maxHeartbeats 1000000

noncomputable def fullWeight (α b : ℝ) (j : ℕ) : ℝ :=
    1+max 0 (Real.log (CenteredGreenTail.X α j)-b)

theorem fullWeight_one (α b : ℝ) (j : ℕ) : 1≤fullWeight α b j := by
  unfold fullWeight
  linarith [le_max_left (0:ℝ) (Real.log (CenteredGreenTail.X α j)-b)]

theorem trunc_eq (α b L : ℝ) (hL : 1≤L) :
    truncWeight (fullWeight α b) (fullWeight_one α b) L hL=1+P α b (L-1) (by linarith) := by
  ext x j
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,lp.coeFn_add,Pi.add_apply]
  unfold truncWeight P
  rw [diagOp_apply,diagOp_apply]
  have E : min L (fullWeight α b j)=1+tlog α b (L-1) j := by
    unfold fullWeight tlog clip
    rcases le_total (L-1) (max 0 (Real.log (CenteredGreenTail.X α j)-b)) with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)]
      ring
    · rw [min_eq_right h,min_eq_right (by linarith)]
  dsimp only
  rw [E]
  ring

theorem truncInv_eq (α b L : ℝ) (hL : 1≤L) :
    truncInverse (fullWeight α b) (fullWeight_one α b) L hL=invW α b (L-1) (by linarith) := by
  ext x j
  unfold truncInverse inverseWeight invW
  rw [diagOp_apply,diagOp_apply]
  have E : min L (fullWeight α b j)=1+tlog α b (L-1) j := by
    unfold fullWeight tlog clip
    rcases le_total (L-1) (max 0 (Real.log (CenteredGreenTail.X α j)-b)) with h|h
    · rw [min_eq_left h,min_eq_left (by linarith)];ring
    · rw [min_eq_right h,min_eq_right (by linarith)]
  dsimp only
  rw [E]

theorem inverse_single (w : ℕ→ℝ) (hw : ∀ j,1≤w j) (j : ℕ) :
    inverseWeight w hw (lp.single 2 j 1)=(w j)⁻¹ • lp.single 2 j 1 := by
  unfold inverseWeight
  exact diagOp_single _ _ _ _ _

theorem omitted_unclipped (α a : ℝ) (hα : 1/2≤α) (ha : 0<a) (p : ℕ) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,∀ b:ℝ,
      let A := smoothOp α hα (Uomit a (ρ n))
      ∃ B:Seq→L[ℝ] Seq,
        ‖A‖≤K*((n:ℝ)⁻¹)^p ∧ ‖B‖≤K*((n:ℝ)⁻¹)^p ∧
        ∀ i j,B (lp.single 2 j 1) i=
          (fullWeight α b i/fullWeight α b j)*A (lp.single 2 j 1) i := by
  obtain ⟨K,hK,H⟩:=omitted_ops_n_rate α a hα ha
  refine ⟨K,hK,?_⟩
  filter_upwards [H p] with n Hn b
  let A := smoothOp α hα (Uomit a (ρ n))
  let C := K*((n:ℝ)⁻¹)^p
  have hC : 0≤C := by dsimp [C];positivity
  have HC (L:ℝ) (hL:1≤L) : ‖truncWeight (fullWeight α b) (fullWeight_one α b) L hL*A*
      truncInverse (fullWeight α b) (fullWeight_one α b) L hL‖≤C := by
    rw [trunc_eq α b L hL,truncInv_eq α b L hL]
    exact Hn.2 b (L-1) (by linarith)
  obtain ⟨B,hB,HB⟩:=unclipped_exists A (fullWeight α b) (fullWeight_one α b) C hC HC
  refine ⟨B,Hn.1,hB,?_⟩
  intro i j
  rw [HB,inverse_single,map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  ring

#print axioms trunc_eq
#print axioms truncInv_eq
#print axioms omitted_unclipped
end HilbertOmittedUnclipped
