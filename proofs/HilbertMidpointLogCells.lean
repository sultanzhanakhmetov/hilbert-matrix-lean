import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
open Filter Set
open scoped Topology
namespace HilbertMidpointLogCells
set_option maxHeartbeats 1000000

noncomputable def logError (t : ℝ) : ℝ := Real.log (1+t)-Real.log (1-t)-2*t

theorem logError_deriv (t : ℝ) (ht : |t|<1) :
    HasDerivAt logError (2*t^2/(1-t^2)) t := by
  have h1 : 0<1+t := by linarith [(abs_lt.mp ht).1]
  have h2 : 0<1-t := by linarith [(abs_lt.mp ht).2]
  have H1 := (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_id t).const_add 1)
  have H3 := ((hasDerivAt_id t).const_mul 2)
  have H2' := (Real.hasDerivAt_log h2.ne').comp t ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t))
  have H1' := (Real.hasDerivAt_log h1.ne').comp t ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t))
  have H := (H1'.sub H2').sub H3
  convert H using 1
  simp
  have Hd : 1-t^2≠0 := by rw [show 1-t^2=(1+t)*(1-t) by ring]; exact mul_ne_zero h1.ne' h2.ne'
  field_simp [h1.ne',h2.ne',Hd]
  <;> ring

theorem logError_bound (t : ℝ) (ht : 0<t) (ht' : t≤1/2) :
    0≤logError t ∧ logError t≤3*t^3 := by
  obtain ⟨s,hs,H⟩:=exists_deriv_eq_slope logError ht (by
    intro x hx
    exact (logError_deriv x (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).continuousAt.continuousWithinAt)
    (fun x hx=>(logError_deriv x (abs_lt.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩)).differentiableAt.differentiableWithinAt)
  rw [(logError_deriv s (abs_lt.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)).deriv] at H
  have E : logError 0=0 := by simp [logError]
  rw [E,sub_zero,sub_zero] at H
  have hs2 : 0≤s^2 := sq_nonneg _
  have hden : 0<1-s^2 := by nlinarith [hs.1,hs.2]
  have HH : logError t=(2*s^2/(1-s^2))*t := ((eq_div_iff ht.ne').mp H).symm
  rw [HH]
  constructor
  · positivity
  · have J : 2*s^2/(1-s^2)≤3*t^2 := by
      apply (div_le_iff₀ hden).2
      have hsle : s^2≤t^2 := pow_le_pow_left₀ hs.1.le hs.2.le 2
      have hd : 3/4≤1-s^2 := by nlinarith [hs.1,hs.2]
      nlinarith [mul_le_mul_of_nonneg_left hd (show 0≤3*t^2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right J ht.le]

theorem centered_length (X : ℝ) (hX : 1≤X) :
    |(Real.log (X+1/2)-Real.log (X-1/2))-1/X|≤1/X^3 := by
  let t := 1/(2*X)
  have ht : 0<t := by positivity
  have ht' : t≤1/2 := by dsimp [t];apply (div_le_div_iff₀ (by positivity) (by norm_num : 0<(2:ℝ))).2;linarith
  have EX1 : X+1/2=X*(1+t) := by dsimp [t];field_simp <;> ring
  have EX2 : X-1/2=X*(1-t) := by dsimp [t];field_simp <;> ring
  have E : (Real.log (X+1/2)-Real.log (X-1/2))-1/X=logError t := by
    rw [EX1,EX2,Real.log_mul (by positivity : X≠0) (by linarith : 1+t≠0),Real.log_mul (by positivity : X≠0) (by linarith : 1-t≠0)]
    unfold logError
    dsimp [t]
    ring
  rw [E,abs_of_nonneg (logError_bound t ht ht').1]
  refine (logError_bound t ht ht').2.trans ?_
  dsimp [t]
  field_simp
  <;> nlinarith

theorem centered_offset (X : ℝ) (hX : 1≤X) :
    |(Real.log (X+1/2)+Real.log (X-1/2))/2-Real.log X|≤1/X^2 := by
  let t := 1/(2*X)
  have ht : 0<t := by positivity
  have ht' : t≤1/2 := by dsimp [t];apply (div_le_div_iff₀ (by positivity) (by norm_num : 0<(2:ℝ))).2;linarith
  have EX1 : X+1/2=X*(1+t) := by dsimp [t];field_simp <;> ring
  have EX2 : X-1/2=X*(1-t) := by dsimp [t];field_simp <;> ring
  have hden : 0<1-t^2 := by nlinarith
  have E : (Real.log (X+1/2)+Real.log (X-1/2))/2-Real.log X=Real.log (1-t^2)/2 := by
    rw [EX1,EX2,Real.log_mul (by positivity : X≠0) (by linarith : 1+t≠0),Real.log_mul (by positivity : X≠0) (by linarith : 1-t≠0)]
    rw [show 1-t^2=(1+t)*(1-t) by ring,Real.log_mul (by linarith : 1+t≠0) (by linarith : 1-t≠0)]
    ring
  rw [E,abs_div,abs_of_nonpos (Real.log_nonpos hden.le (by nlinarith)),abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  have J := Real.one_sub_inv_le_log_of_pos hden
  have H : t^2/(1-t^2)≤2*t^2 := by apply (div_le_iff₀ hden).2; nlinarith [show t^2≤1/4 by nlinarith, sq_nonneg t]
  have H' : -Real.log (1-t^2)≤2*t^2 := by
    have E : (1-t^2)⁻¹-1=t^2/(1-t^2) := by field_simp <;> ring
    rw [← E] at H
    linarith
  dsimp [t] at H'
  apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).2
  have E : 2*(1/(2*X))^2≤(1/X^2)*2 := by field_simp <;> norm_num
  linarith
#print axioms centered_length
#print axioms centered_offset
end HilbertMidpointLogCells
