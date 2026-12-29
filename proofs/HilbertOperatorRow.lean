import Mathlib.Analysis.InnerProductSpace.l2Space
open Filter Set
open scoped Topology ENNReal
namespace HilbertOperatorRow

abbrev Seq := lp (fun _ : ℕ=>ℝ) 2
set_option maxHeartbeats 1000000
noncomputable def coordinate (i : ℕ) : Seq →L[ℝ] ℝ :=
  ({ toFun := fun f => f i
     map_add' := fun f g => rfl
     map_smul' := fun c f => rfl } : Seq →ₗ[ℝ] ℝ).mkContinuous 1
    (fun f => by simpa using lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) f i)

theorem row_hasSum (A : Seq→L[ℝ] Seq) (x : Seq) (i : ℕ) :
    HasSum (fun j:ℕ=>A (lp.single 2 j 1) i*x j) (A x i) := by
  have H := ((coordinate i).comp A).hasSum
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞)≠⊤) x)
  convert H using 1
  funext j
  change _ = A (lp.single 2 j (x j)) i
  have Hs : lp.single (E:=fun _ : ℕ=>ℝ) 2 j (x j) = (x j) • lp.single 2 j (1:ℝ) := by
    rw [← lp.single_smul];simp [smul_eq_mul]
  rw [Hs,map_smul]
  change _=x j*A (lp.single 2 j 1) i
  ring

theorem weighted_action (A B : Seq→L[ℝ] Seq) (w : ℕ→ℝ) (hw : ∀ j,0<w j)
    (H : ∀ i j,B (lp.single 2 j 1) i=(w i/w j)*A (lp.single 2 j 1) i)
    (x y : Seq) (hy : ∀ j,y j=w j*x j) :
    ∀ i,B y i=w i*A x i := by
  intro i
  have H1:=row_hasSum B y i
  have H2:=(row_hasSum A x i).mul_left (w i)
  apply H1.unique
  convert H2 using 1
  funext j
  rw [H,hy]
  field_simp [(hw j).ne']

#print axioms row_hasSum
#print axioms weighted_action
end HilbertOperatorRow
