import Hilbert18UniformCoercivity
import HilbertCriticalWFlat
open Set Filter
open scoped Topology
namespace Hilbert18UniformFlat
open HilbertWFlat HilbertCriticalWFlat ReferenceFlatTail

theorem beta_bound (A a : ℝ) (hA : 0≤A) (ha : a∈Icc 0 A) : beta a≤beta A := by
  unfold beta
  rw [Real.cosh_le_cosh,abs_of_nonneg (mul_nonneg Real.pi_pos.le ha.1),abs_of_nonneg (mul_nonneg Real.pi_pos.le hA)]
  exact mul_le_mul_of_nonneg_left ha.2 Real.pi_pos.le

theorem uniform_denom_near (A : ℝ) (hA : 0≤A) :
    ∃ r>0,r<1 ∧ ∀ a∈Icc 0 A, ∀ u<r, (1/2:ℝ)≤denom a u := by
  have Hcont : ContinuousAt E 0 := (E_Cn 1).continuousOn.continuousAt (Iio_mem_nhds (by norm_num))
  have Hβ : 0<beta A := Real.cosh_pos _
  let ε:=1/(4*beta A)
  have hε:0<ε := by dsimp [ε];positivity
  have H := Hcont.eventually (Iio_mem_nhds (show E 0<ε by rw [E_zero];exact hε))
  rw [Metric.eventually_nhds_iff] at H
  obtain ⟨δ,hδ,HD⟩:=H
  let r:=min δ (1/2)
  refine ⟨r,lt_min hδ (by norm_num),(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro a ha u hu
  by_cases h : u≤0
  · norm_num [denom,E_nonpos u h]
  · have hu0:0<u := lt_of_not_ge h
    have hE : E u<ε := HD (by
      rw [Real.dist_eq,sub_zero,abs_of_pos hu0]
      exact hu.trans_le (min_le_left _ _))
    have hβa:0<beta a := Real.cosh_pos _
    have hβle := beta_bound A a hA ha
    have hP : 2*beta a*E u≤(1/2:ℝ) := by
      by_cases hEu:0≤E u
      · have H1 := mul_le_mul_of_nonneg_right hβle hEu
        have H2 := mul_lt_mul_of_pos_left hE Hβ
        have Hε : beta A*ε=1/4 := by dsimp [ε];field_simp [Hβ.ne']
        nlinarith only [H1,H2,Hε]
      · have H := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0≤2*beta a) (le_of_not_ge hEu)
        linarith
    unfold denom
    linarith [sq_nonneg (E u)]

theorem flat_eq_nonnegative (a u : ℝ) (ha : 0≤a) (hu : u<1) (hd : 0<denom a u) :
    Wspec a u=flatW a u := by
  rcases eq_or_lt_of_le ha with rfl|h
  · exact Wspec_flat_eq_crit u hu hd
  · exact Wspec_flat_eq a u h hu hd

theorem flat_joint_smoothAt (p : ℝ × ℝ) (hp : p.2<1) (hd : denom p.1 p.2≠0) (m : ℕ) :
    ContDiffAt ℝ m (fun p : ℝ × ℝ => flatW p.1 p.2) p := by
  have HE : ContDiffAt ℝ m E p.2 := (E_Cn m).contDiffAt (Iio_mem_nhds hp)
  have HEs : ContDiffAt ℝ m (fun p : ℝ × ℝ => E p.2) p :=
    HE.comp p contDiffAt_snd
  have Hb : ContDiffAt ℝ m (fun p : ℝ × ℝ => beta p.1) p := by unfold beta; fun_prop
  have HC : ContDiffAt ℝ m (fun p : ℝ × ℝ => C0 p.1) p := by unfold C0; fun_prop
  have HD : ContDiffAt ℝ m (fun p : ℝ × ℝ => denom p.1 p.2) p := by
    unfold denom
    exact (contDiffAt_const.add (HEs.pow 2)).sub ((contDiffAt_const.mul Hb).mul HEs)
  unfold flatW
  exact ((contDiffAt_const.sub (HC.mul contDiffAt_snd)).mul ((contDiffAt_const.mul Hb).mul HEs)).div HD hd

#print axioms beta_bound
#print axioms uniform_denom_near
#print axioms flat_eq_nonnegative
#print axioms flat_joint_smoothAt
end Hilbert18UniformFlat
