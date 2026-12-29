import HilbertTransfer

open Filter Set MeasureTheory intervalIntegral
open scoped Topology Interval
namespace DividedFrequencyJet
set_option maxHeartbeats 1000000

variable (g : ℕ→ℝ→ℝ) (hg : ∀ n a, HasDerivAt (g n) (g (n+1) a) a)

noncomputable def divided (n : ℕ) (a : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..1, t^n*g (n+1) (t*a)

include hg
theorem jet_cont (n : ℕ) : Continuous (g n) :=
  continuous_iff_continuousAt.mpr (fun a => (hg n a).continuousAt)

theorem integrand_cont (n : ℕ) (a : ℝ) : Continuous (fun t : ℝ => t^n*g (n+1) (t*a)) :=
  (continuous_id.pow n).mul ((jet_cont g hg (n+1)).comp (continuous_id.mul continuous_const))

theorem divided_hasDeriv (n : ℕ) (a : ℝ) :
    HasDerivAt (divided g n) (divided g (n+1) a) a := by
  let R := |a|+1
  have hC := isCompact_Icc.bddAbove_image ((continuous_abs.comp (jet_cont g hg (n+2))).continuousOn :
    ContinuousOn (fun x : ℝ => |g (n+2) x|) (Icc (-R) R))
  obtain ⟨C,hC⟩ := hC
  unfold divided
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (ε:=1) (bound:=fun _ : ℝ => max C 0)
    (F:=fun x t => t^n*g (n+1) (t*x))
    (F':=fun x t => t^(n+1)*g (n+2) (t*x))
    (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall (fun x => (integrand_cont g hg n x).aestronglyMeasurable)
  · exact (integrand_cont g hg n a).intervalIntegrable 0 1
  · exact (integrand_cont g hg (n+1) a).aestronglyMeasurable
  · apply Eventually.of_forall
    intro t ht x hx
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    have ht0 : 0≤t := ht.1.le
    have ht1 : t≤1 := ht.2
    have Hx : |x|≤R := by
      have Hx := Metric.mem_ball.mp hx
      rw [Real.dist_eq] at Hx
      have HH := abs_add_le (x-a) a
      rw [sub_add_cancel] at HH
      dsimp [R]
      linarith
    have Htx : |t*x|≤R := by
      rw [abs_mul,abs_of_nonneg ht0]
      calc
        _ ≤ 1*|x| := mul_le_mul_of_nonneg_right ht1 (abs_nonneg x)
        _ ≤ _ := by simpa using Hx
    have Htx' := abs_le.mp Htx
    have HH : |g (n+2) (t*x)|≤C := hC (Set.mem_image_of_mem _ Htx')
    rw [Real.norm_eq_abs, abs_mul,abs_pow,abs_of_nonneg ht0]
    calc
      _ ≤ 1*|g (n+2) (t*x)| := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) (abs_nonneg _)
      _ ≤ max C 0 := by simpa using HH.trans (le_max_left C 0)
  · exact continuous_const.intervalIntegrable 0 1
  · apply Eventually.of_forall
    intro t ht x hx
    have H := ((hg (n+1) (t*x)).comp x ((hasDerivAt_id x).const_mul t)).const_mul (t^n)
    convert H using 1
    simp [pow_succ]; ring

theorem divided_iterated (n : ℕ) (a : ℝ) :
    iteratedDeriv n (divided g 0) a=divided g n a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ,show iteratedDeriv n (divided g 0)=divided g n from funext ih]
    exact (divided_hasDeriv g hg n a).deriv

theorem divided_eq (a : ℝ) (ha : a≠0) (h0 : g 0 0=0) : divided g 0 a=g 0 a/a := by
  unfold divided
  simp only [pow_zero,one_mul]
  have H : (∫ t in (0:ℝ)..1, a*g 1 (t*a))=g 0 a-g 0 0 := by
    have HH : (∫ t in (0:ℝ)..1,a*g 1 (t*a))=(fun x => g 0 (x*a)) 1-(fun x => g 0 (x*a)) 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => g 0 (x*a)) (f':=fun x => a*g 1 (x*a))
      · intro x hx
        convert (hg 0 (x*a)).comp x ((hasDerivAt_id x).mul_const a) using 1 <;> simp [mul_comm]
      · exact (continuous_const.mul ((jet_cont g hg 1).comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    simpa using HH
  rw [intervalIntegral.integral_const_mul,h0,sub_zero] at H
  exact (eq_div_iff ha).2 (by linarith [show (∫ t in (0:ℝ)..1,g 1 (t*a))*a=a*(∫ t in (0:ℝ)..1,g 1 (t*a)) by ring])

theorem divided_bound (n : ℕ) (a B : ℝ) (H : ∀ x, |x|≤|a| → |g (n+1) x|≤B) :
    |divided g n a|≤B := by
  rw [divided,← Real.norm_eq_abs]
  have HH : ‖∫ t in (0:ℝ)..1,t^n*g (n+1) (t*a)‖≤B*|1-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le (by norm_num : (0:ℝ)≤1)] at ht
    rw [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht.1.le]
    have Hta : |t*a|≤|a| := by
      rw [abs_mul,abs_of_nonneg ht.1.le]
      simpa using mul_le_mul_of_nonneg_right ht.2 (abs_nonneg a)
    calc
      _ ≤ 1*|g (n+1) (t*a)| := mul_le_mul_of_nonneg_right (pow_le_one₀ ht.1.le ht.2) (abs_nonneg _)
      _ ≤ _ := by simpa using H _ Hta
  simpa using HH

#print axioms divided_hasDeriv
#print axioms divided_iterated
#print axioms divided_eq
#print axioms divided_bound
end DividedFrequencyJet
