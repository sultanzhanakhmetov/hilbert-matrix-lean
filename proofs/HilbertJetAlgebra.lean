import HilbertJetNorm
import HilbertTransfer

open Filter Set Finset
open scoped Topology
namespace HilbertJetAlgebra
open HilbertJetNorm
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

theorem jet5_congr (f g : ℝ→A) (x : ℝ) (h : f=ᶠ[𝓝 x] g) : jet5 f x=jet5 g x := by
  unfold jet5
  apply sum_congr rfl
  intro m hm
  rw [h.iteratedDeriv_eq m]

theorem jet5_const (c : A) (x : ℝ) : jet5 (fun _ : ℝ => c) x=‖c‖ := by
  unfold jet5
  norm_num [Finset.sum_range_succ,iteratedDeriv_succ]

theorem jet5_one (x : ℝ) : jet5 (fun _ : ℝ => (1:A)) x=1 := by rw [jet5_const,norm_one]

theorem jet5_add (f g : ℝ→A) (x : ℝ) (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x) :
    jet5 (f+g) x≤jet5 f x+jet5 g x := by
  unfold jet5
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro m hm
  have hm' : m≤5 := by have H := mem_range.mp hm; omega
  have h1 : ContDiffAt ℝ m f x := hf.of_le (by exact_mod_cast hm')
  have h2 : ContDiffAt ℝ m g x := hg.of_le (by exact_mod_cast hm')
  rw [iteratedDeriv_add h1 h2]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem jet5_neg (f : ℝ→A) (x : ℝ) : jet5 (-f) x=jet5 f x := by
  unfold jet5
  apply sum_congr rfl
  intro m hm
  rw [iteratedDeriv_neg,norm_neg]

theorem jet5_sub (f g : ℝ→A) (x : ℝ) (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x) :
    jet5 (f-g) x≤jet5 f x+jet5 g x := by
  rw [sub_eq_add_neg]
  exact (jet5_add f (-g) x hf hg.neg).trans_eq (by rw [jet5_neg])

theorem jet5_deriv_le (f : ℝ→A) (x : ℝ) (m : ℕ) (hm : m≤5) :
    ‖iteratedDeriv m f x‖≤(m.factorial:ℝ)*jet5 f x := by
  have H : ‖iteratedDeriv m f x‖/(m.factorial:ℝ)≤jet5 f x := by
    unfold jet5
    exact
      single_le_sum (f:=fun i : ℕ => ‖iteratedDeriv i f x‖/(i.factorial:ℝ)) (s:=range 6) (fun i hi => by positivity) (mem_range.mpr (by omega))
  exact ((div_le_iff₀ (by positivity : 0<(m.factorial:ℝ))).mp H).trans_eq (mul_comm _ _)

theorem norm_le_jet5 (f : ℝ→A) (x : ℝ) : ‖f x‖≤jet5 f x := by
  simpa using jet5_deriv_le f x 0 (by norm_num)

/-- Neumann perturbation bound in the actual five-jet norm; the inverse
need only be a smooth local inverse, which permits restriction to an open frequency interval. -/
theorem jet5_inverse_defect (D V : ℝ→A) (x : ℝ) (hD : ContDiffAt ℝ 5 D x)
    (hV : ContDiffAt ℝ 5 V x) (hEq : (fun y => V y*(1+D y))=ᶠ[𝓝 x] (fun _ => 1))
    (hsmall : jet5 D x≤1/2) :
    jet5 (V-1) x≤2*jet5 D x := by
  have H : V-1=ᶠ[𝓝 x] -(V*D) := by
    filter_upwards [hEq] with y hy
    change V y-1= -(V y*D y)
    change V y*(1+D y)=1 at hy
    calc
      _=V y-V y*(1+D y) := by rw [hy]
      _=_ := by noncomm_ring
  have H1 : jet5 (V-1) x≤jet5 V x*jet5 D x := by
    rw [jet5_congr _ _ x H,jet5_neg]
    exact jet5_mul V D x hV hD
  have H2 : jet5 V x≤jet5 (V-1) x+1 := by
    have E : V=(V-1)+1 := by abel
    conv_lhs=>rw [E]
    exact (jet5_add (V-1) 1 x (hV.sub contDiffAt_const) contDiffAt_const).trans_eq (by rw [show (1:ℝ→A)=(fun _ => 1) by rfl,jet5_one])
  have H3 := H1.trans (mul_le_mul_of_nonneg_right H2 (jet5_nonneg D x))
  nlinarith [mul_nonneg (jet5_nonneg (V-1) x) (show 0≤1/2-jet5 D x by linarith)]

#print axioms jet5_congr
#print axioms jet5_add
#print axioms jet5_deriv_le
#print axioms jet5_inverse_defect
end HilbertJetAlgebra
