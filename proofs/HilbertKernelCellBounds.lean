import HilbertKernelRegularity
import HilbertLogCellPartition
import HilbertQuadratureProduct
open Filter Set
open scoped Topology Interval
namespace HilbertKernelCellBounds
open HilbertKernelRegularity HilbertLogCellPartition HilbertMidpointGeometry
set_option maxHeartbeats 1000000

theorem common_plus_bounds (a η : ℝ) (hη : 0<η) (hη' : η<1/2) :
    ∃ C>0,∀ x≥0,|plus a x|≤C*Real.exp (-η*x) ∧
       |deriv (plus a) x|≤C*Real.exp (-η*x) ∧
       |deriv (deriv (plus a)) x|≤C*Real.exp (-η*x) := by
  obtain ⟨C0,h0,H0⟩:=plus_deriv_decay a η hη hη' 0
  obtain ⟨C1,h1,H1⟩:=plus_deriv_decay a η hη hη' 1
  obtain ⟨C2,h2,H2⟩:=plus_deriv_decay a η hη hη' 2
  refine ⟨C0+C1+C2,by positivity,?_⟩
  intro x hx
  have P0 := H0 x hx
  have P1 := H1 x hx
  have P2 := H2 x hx
  simp only [iteratedDeriv_succ,iteratedDeriv_zero] at P0 P1 P2
  exact ⟨P0.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    P1.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)),
    P2.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩

theorem exp_cell (N : ℝ) (hN : 1≤N) (i j : ℕ) (z η : ℝ) (hη : 0≤η)
    (hz : z∈Icc (lo N (X N j)) (hi N (X N j))) :
    Real.exp (-η*z)≤Real.exp η*Real.exp (-η*t N j) ∧
    Real.exp (-η*|t N i-z|)≤Real.exp η*Real.exp (-η*|t N i-t N j|) := by
  have hX : 1≤X N j := by unfold X;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have H := (node_distance N (X N j) z (by linarith) hX hz).trans (one_div_le_one_div_of_le (by norm_num) hX)
  change |z-t N j|≤1/1 at H
  norm_num at H
  have H' : |t N i-t N j|≤|t N i-z|+1 := by
    have P := abs_add_le (t N i-z) (z-t N j)
    rw [show t N i-z+(z-t N j)=t N i-t N j by ring] at P
    linarith
  constructor
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp H).1])
  · rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)

theorem kernel_abs_plus (a x : ℝ) (ha : 0<a) :
    kernel a x=plus a |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,kernel_plus a x h]
  · rw [abs_of_nonpos h,← kernel_plus a (-x) (by linarith),kernel_even a x ha]

theorem affine_plus (a b s : ℝ) (hs : |s|=1) :
    let f:=fun z:ℝ=>plus a (s*(z-b))
    let f1:=fun z:ℝ=>s*deriv (plus a) (s*(z-b))
    let f2:=fun z:ℝ=>deriv (deriv (plus a)) (s*(z-b))
    (∀ z,HasDerivAt f (f1 z) z) ∧ (∀ z,HasDerivAt f1 (f2 z) z) := by
  dsimp
  have Hdiff := (plus_smooth a 2).differentiable (by norm_num)
  have Hdiff1 : Differentiable ℝ (deriv (plus a)) := (plus_smooth a 2).differentiable_deriv_two
  have Hs : s*s=1 := by nlinarith [sq_abs s,congrArg (fun x:ℝ=>x^2) hs]
  constructor
  · intro z
    convert (Hdiff (s*(z-b))).hasDerivAt.comp z (((hasDerivAt_id z).sub_const b).const_mul s) using 1 <;> ring
  · intro z
    convert ((Hdiff1 (s*(z-b))).hasDerivAt.comp z (((hasDerivAt_id z).sub_const b).const_mul s)).const_mul s using 1
    simp only [id_eq,mul_one]
    rw [← mul_assoc,mul_comm s (deriv (deriv (plus a)) (s*(z-b))),mul_assoc,Hs,mul_one]

#print axioms common_plus_bounds
#print axioms exp_cell
#print axioms kernel_abs_plus
#print axioms affine_plus
end HilbertKernelCellBounds
