import HilbertTailCompression
import HilbertReciprocalCoercivity
import HilbertOperatorRow
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertTailPivot
open HilbertTailCompression HilbertOperatorRow CoerciveCompression
set_option maxHeartbeats 1500000

noncomputable def e0 : Seq := lp.single 2 0 1

theorem shift_zero (x : Seq) : shift 1 x 0=0 := by
  have H := row_hasSum (shift 1) x 0
  have E (j:ℕ) : shift 1 (lp.single 2 j 1) 0=0 := by rw [shift_single];simp [lp.single_apply,Pi.single_apply]
  simp_rw [E,zero_mul] at H
  exact H.unique (hasSum_zero : HasSum (fun _ : ℕ => (0:ℝ)) 0)

theorem zero_tail (x : Seq) (h : (shift 1).adjoint x=0) : x=x 0 • e0 := by
  apply lp.ext
  funext i
  cases i with
  | zero=>simp [e0]
  | succ i=>
    have H:=congrArg (fun x:Seq=>x i) h
    change ((shift 1).adjoint x) i=(0:Seq) i at H
    rw [shift_adjoint_coordinate] at H
    have H' : x (i+1)=0 := by simpa [Nat.add_comm] using H
    rw [H']
    simp [e0,lp.single_apply,Pi.single_apply]

theorem shift_inner (x y:Seq) : ⟪shift 1 x,shift 1 y⟫_ℝ=⟪x,y⟫_ℝ :=
  (shiftIso 1).inner_map_map x y

theorem pivot (K:Seq→L[ℝ] Seq) (c:ℝ) (hc:0<c)
    (Hc:∀ x,c*‖x‖^2≤⟪K x,x⟫_ℝ) (hK:K.adjoint=K) :
    let C:=tail 1 K
    let z:=(shift 1).adjoint (K e0)
    let d:=K e0 0-⟪z,Ring.inverse C z⟫_ℝ
    0<d ∧ Ring.inverse K e0 0=d⁻¹ := by
  dsimp only
  let C:=tail 1 K
  let z:=(shift 1).adjoint (K e0)
  let v:=Ring.inverse C z
  let p:=e0-shift 1 v
  let d:=K e0 0-⟪z,v⟫_ℝ
  have Hlow (x:Seq):c*‖x‖^2≤⟪C x,x⟫_ℝ := by
    have H:=Hc (shift 1 x)
    rw [show ‖shift 1 x‖=‖x‖ from (shiftIso 1).norm_map x] at H
    change _≤⟪(shift 1).adjoint (K (shift 1 x)),x⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left]
    exact H
  have HU := coercive_unit C c hc Hlow
  have Hv : C v=z := by
    have H:=congrArg (fun T:Seq→L[ℝ] Seq=>T z) (Ring.mul_inverse_cancel C HU)
    exact H
  have Hp0 : p 0=1 := by
    unfold p
    rw [lp.coeFn_sub,Pi.sub_apply,shift_zero]
    simp [e0]
  have Htail : (shift 1).adjoint (K p)=0 := by
    unfold p
    rw [map_sub,map_sub]
    change z-C v=0
    rw [Hv,sub_self]
  have Hcoord : K p 0=d := by
    unfold p d
    rw [map_sub,lp.coeFn_sub,Pi.sub_apply]
    congr 1
    calc
      K (shift 1 v) 0 = ⟪e0,K (shift 1 v)⟫_ℝ := by simp [e0,lp.inner_single_left]
      _ = ⟪K e0,shift 1 v⟫_ℝ := by rw [← ContinuousLinearMap.adjoint_inner_left,hK]
      _ = ⟪z,v⟫_ℝ := by unfold z;rw [ContinuousLinearMap.adjoint_inner_left]
  have HKp : K p=d • e0 := by rw [zero_tail (K p) Htail,Hcoord]
  have Hpos : 0<d := by
    have H:=Hc p
    rw [HKp,real_inner_smul_left] at H
    have Hinner : ⟪e0,p⟫_ℝ=1 := by simp [e0,lp.inner_single_left,Hp0]
    rw [Hinner,mul_one] at H
    have hp : p≠0 := by intro h;rw [h] at Hp0;norm_num at Hp0
    have Hpos : 0<c*‖p‖^2 := by exact mul_pos hc (sq_pos_of_pos (norm_pos_iff.mpr hp))
    exact Hpos.trans_le H
  have HKU := coercive_unit K c hc Hc
  have HI : Ring.inverse K (K p)=p := by
    have H:=congrArg (fun T:Seq→L[ℝ] Seq=>T p) (Ring.inverse_mul_cancel K HKU)
    exact H
  rw [HKp,map_smul] at HI
  have HE := congrArg (fun x:Seq=>x 0) HI
  change (d • Ring.inverse K e0) 0=p 0 at HE
  rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Hp0] at HE
  refine ⟨Hpos,?_⟩
  change Ring.inverse K e0 0=d⁻¹
  rw [← one_div]
  apply (eq_div_iff Hpos.ne').mpr
  linarith

#print axioms pivot
end HilbertTailPivot
