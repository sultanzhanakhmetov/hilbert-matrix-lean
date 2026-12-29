import HilbertQuadratureProduct
import HilbertLogCellPartition
import HilbertScalarCubeBound
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertMidpointPairing
open HilbertQuadratureProduct HilbertLogCellPartition HilbertMidpointGeometry
set_option maxHeartbeats 1000000

theorem cell_nonnegative (N : ℝ) (hN : 0<N) (j : ℕ) :
    Icc (lo N (X N j)) (hi N (X N j)) ⊆ Ici 0 := by
  intro z hz
  have H := (edge_strict N hN).monotone (Nat.zero_le j)
  rw [edge_zero N hN,← edge_lo] at H
  exact H.trans hz.1

theorem local_decay (N : ℝ) (hN : 1≤N) (j : ℕ) (η : ℝ) (hη : 0≤η)
    (z : ℝ) (hz : z∈Icc (lo N (X N j)) (hi N (X N j))) :
    Real.exp (-η*z)≤Real.exp η*Real.exp (-η*t N j) := by
  have hx : 1≤X N j := by unfold X;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have H := (node_distance N (X N j) z (by linarith) hx hz).trans (one_div_le_one_div_of_le (by norm_num) hx)
  change |z-t N j|≤1/1 at H
  norm_num at H
  rw [← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp H).1])

theorem pairing (η C D : ℝ) (hη : 0<η) (hC : 0≤C) (hD : 0≤D)
    (u u1 u2 v v1 v2 : ℝ→ℝ)
    (U : ∀ x≥0,|u x|≤C*Real.exp (-η*x) ∧ |u1 x|≤C*Real.exp (-η*x) ∧ |u2 x|≤C*Real.exp (-η*x))
    (V : ∀ x≥0,|v x|≤D*Real.exp (-η*x) ∧ |v1 x|≤D*Real.exp (-η*x) ∧ |v2 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (Hu1 : ∀ x≥0,HasDerivWithinAt u1 (u2 x) (Ici 0) x)
    (Hv : ∀ x≥0,HasDerivWithinAt v (v1 x) (Ici 0) x)
    (Hv1 : ∀ x≥0,HasDerivWithinAt v1 (v2 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) :
    Summable (fun j:ℕ=>u (t N j)*v (t N j)/X N j) ∧
    |(∫ z in Ioi (0:ℝ),u z*v z)-∑' j:ℕ,u (t N j)*v (t N j)/X N j|≤52*C*D/N^2 := by
  have hp : 0<N := by linarith
  let f:=fun z:ℝ=>u z*v z
  let b:=fun j:ℕ=>∫ z:ℝ in lo N (X N j)..hi N (X N j),f z
  let s:=fun j:ℕ=>u (t N j)*v (t N j)/X N j
  let e:=fun j:ℕ=>b j-s j
  have hF : IntegrableOn f (Ioi 0) := by
    have Hcont : ContinuousOn f (Ici 0) := (show ContinuousOn u (Ici 0) from fun x hx=>(Hu x hx).continuousWithinAt).mul
      (fun x hx=>(Hv x hx).continuousWithinAt)
    have H := (integrableOn_exp_mul_Ioi (show -(2*η)<0 by linarith) 0).const_mul (C*D)
    apply H.mono' ((Hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz
    have hz' : 0≤z := hz.le
    rw [Real.norm_eq_abs,show f z=u z*v z by rfl,abs_mul]
    refine (mul_le_mul (U z hz').1 (V z hz').1 (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show -(2*η)*z=(-η*z)+(-η*z) by ring,Real.exp_add]
    ring
  have Hlocal (j:ℕ) : |e j|≤13*C*D/(X N j)^3 := by
    let S:=Icc (lo N (X N j)) (hi N (X N j))
    have hx : 1≤X N j := by unfold X;linarith [Nat.cast_nonneg (α:=ℝ) j]
    have HU (z:ℝ) (hz:z∈S) : |u z|≤C ∧ |u1 z|≤C ∧ |u2 z|≤C := by
      have h : 0≤z := cell_nonnegative N hp j hz
      have H := U z h
      have E := mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (show -η*z≤0 by nlinarith))
      exact ⟨H.1.trans E,H.2.1.trans E,H.2.2.trans E⟩
    have HV (z:ℝ) (hz:z∈S) : |v z|≤D ∧ |v1 z|≤D ∧ |v2 z|≤D := by
      have h : 0≤z := cell_nonnegative N hp j hz
      have H := V z h
      have E := mul_le_of_le_one_right hD (Real.exp_le_one_iff.mpr (show -η*z≤0 by nlinarith))
      exact ⟨H.1.trans E,H.2.1.trans E,H.2.2.trans E⟩
    exact product_error N (X N j) C D hp hx hC hD u u1 u2 v v1 v2
      (fun z hz=>(Hu z (cell_nonnegative N hp j hz)).mono (cell_nonnegative N hp j))
      (fun z hz=>(Hu1 z (cell_nonnegative N hp j hz)).mono (cell_nonnegative N hp j))
      (fun z hz=>(Hv z (cell_nonnegative N hp j hz)).mono (cell_nonnegative N hp j))
      (fun z hz=>(Hv1 z (cell_nonnegative N hp j hz)).mono (cell_nonnegative N hp j)) HU HV
  have hc := HilbertScalarCubeBound.inv_cube_sum_bound (N+1/2) (by linarith)
  have Hc : Summable (fun j:ℕ=>1/(X N j)^3) ∧ (∑' j:ℕ,1/(X N j)^3)≤4/N^2 := by
    refine ⟨hc.1,hc.2.trans ?_⟩
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have HC : Summable (fun j:ℕ=>13*C*D/(X N j)^3) := by simpa [div_eq_mul_inv] using Hc.1.mul_left (13*C*D)
  have HE : Summable e := Summable.of_norm_bounded HC (fun j=>by simpa only [Real.norm_eq_abs] using Hlocal j)
  have Hb := hF
  rw [← cells_cover N hp] at Hb
  have HB := hasSum_integral_iUnion (fun j:ℕ => measurableSet_Ioc (a:=edge N j) (b:=edge N (j+1))) (cells_disjoint N hp) Hb
  have HBs : Summable b := by
    apply HB.summable.congr
    intro j
    dsimp [b]
    rw [edge_lo,edge_hi,intervalIntegral.integral_of_le ((edge_strict N hp).monotone (Nat.le_succ j))]
  have HS : Summable s := by
    apply (HBs.sub HE).congr
    intro j
    dsimp [e]
    ring
  refine ⟨HS,?_⟩
  have HI := integral_cells N hp f hF
  have E : (∑' j,e j)=(∑' j,b j)-∑' j,s j := HBs.tsum_sub HS
  change |(∫ z in Ioi (0:ℝ),f z)-∑' j,s j|≤_
  rw [HI,← E]
  calc
    _ ≤ ∑' j,|e j| := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm HE.norm
    _ ≤ ∑' j,13*C*D/(X N j)^3 := HE.abs.tsum_le_tsum Hlocal HC
    _ = (13*C*D)*(∑' j:ℕ,1/(X N j)^3) := by simp only [div_eq_mul_inv,one_mul,tsum_mul_left]
    _ ≤ _ := (mul_le_mul_of_nonneg_left Hc.2 (by positivity : 0≤13*C*D)).trans_eq (by ring)

#print axioms pairing
end HilbertMidpointPairing
