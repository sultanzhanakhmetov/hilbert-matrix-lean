import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic

/-!
Auxiliary statements for the construction of asymptotic transfer solutions
in §4.1 of Sultan Zhanakhmetov's paper Hexagon 2612.09139v1.
The product convergence is in an abstract complete normed ring;
the article's specific C^5 matrix norm must still be instantiated.
-/

open Filter Finset
open scoped BigOperators Topology
namespace HilbertTransfer

section Products
variable {A : Type*} [NormedRing A] [NormOneClass A]

/-- Ordered orderedPrefix product, valid in a noncommutative ring. -/
def orderedPrefix (E : ℕ → A) : ℕ → A
  | 0 => 1
  | n+1 => orderedPrefix E n * (1+E n)

theorem prefix_norm (E : ℕ → A) (n : ℕ) :
    ‖orderedPrefix E n‖ ≤ Real.exp (∑ k ∈ Finset.range n, ‖E k‖) := by
  induction n with
  | zero => simp [orderedPrefix]
  | succ n ih =>
    rw [orderedPrefix, Finset.sum_range_succ, Real.exp_add]
    have h : ‖1+E n‖ ≤ Real.exp ‖E n‖ := by
      calc
        _ ≤ ‖(1:A)‖+‖E n‖ := norm_add_le _ _
        _ ≤ _ := by simpa [add_comm] using Real.add_one_le_exp ‖E n‖
    exact (norm_mul_le _ _).trans (mul_le_mul ih h (norm_nonneg _) (Real.exp_nonneg _))

theorem prefix_error (E : ℕ → A) (n : ℕ) :
    ‖orderedPrefix E n-1‖ ≤ Real.exp (∑ k ∈ Finset.range n, ‖E k‖)-1 := by
  induction n with
  | zero => simp [orderedPrefix]
  | succ n ih =>
    rw [orderedPrefix, Finset.sum_range_succ, Real.exp_add]
    have he : orderedPrefix E n * (1+E n)-1 =
      (orderedPrefix E n-1)+orderedPrefix E n*E n := by noncomm_ring
    rw [he]
    calc
      _ ≤ ‖orderedPrefix E n-1‖+‖orderedPrefix E n*E n‖ := norm_add_le _ _
      _ ≤ (Real.exp (∑ k ∈ Finset.range n, ‖E k‖)-1)+
          Real.exp (∑ k ∈ Finset.range n, ‖E k‖)*‖E n‖ :=
        add_le_add ih ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
          (prefix_norm E n) (norm_nonneg _)))
      _ = Real.exp (∑ k ∈ Finset.range n, ‖E k‖)*(1+‖E n‖)-1 := by ring
      _ ≤ _ := sub_le_sub_right
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp ‖E n‖])
          (Real.exp_nonneg _)) _

/-- All finite ordered partial products are Cauchy if the norm of the defect
is summable, with no commutativity assumption. -/
theorem prefix_cauchy (E : ℕ → A) (hE : Summable fun n => ‖E n‖) :
    CauchySeq (orderedPrefix E) := by
  let M := Real.exp (∑' n, ‖E n‖)
  have hM (n : ℕ) : ‖orderedPrefix E n‖ ≤ M :=
    (prefix_norm E n).trans (Real.exp_le_exp.mpr
      (hE.sum_le_tsum _ (fun _ _ => norm_nonneg _)))
  apply cauchySeq_of_dist_le_of_summable (fun n => M*‖E n‖)
  · intro n
    rw [dist_comm, dist_eq_norm, orderedPrefix]
    rw [show orderedPrefix E n*(1+E n)-orderedPrefix E n = orderedPrefix E n*E n by noncomm_ring]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
  · exact hE.mul_left M

/-- The convergent ordered product stays within exp(total defect)-1 of one. -/
theorem prefix_converges [CompleteSpace A] (E : ℕ → A)
    (hE : Summable fun n => ‖E n‖) :
    ∃ P : A, Tendsto (orderedPrefix E) atTop (𝓝 P) ∧
      ‖P-1‖ ≤ Real.exp (∑' n, ‖E n‖)-1 := by
  obtain ⟨P,hP⟩ := cauchySeq_tendsto_of_complete (prefix_cauchy E hE)
  refine ⟨P,hP,?_⟩
  have H : Tendsto (fun n => ‖orderedPrefix E n-1‖) atTop (𝓝 ‖P-1‖) :=
    (hP.sub_const 1).norm
  apply le_of_tendsto' H
  intro n
  exact (prefix_error E n).trans (sub_le_sub_right
    (Real.exp_le_exp.mpr (hE.sum_le_tsum _ (fun _ _ => norm_nonneg _))) _)

/-- Inverse perturbations satisfy exactly the estimate used in Lemma 4.1,
without relying on commutativity. -/
theorem inverse_defect (D V : A) (hV : V*(1+D)=1) (hD : ‖D‖ ≤ 1/2) :
    ‖V-1‖ ≤ 2*‖D‖ := by
  have he : V-1= -(V*D) := by
    calc
      V-1 = V-V*(1+D) := by rw [hV]
      _ = _ := by noncomm_ring
  have h₁ : ‖V-1‖ ≤ ‖V‖*‖D‖ := by rw [he, norm_neg]; exact norm_mul_le _ _
  have h₂ : ‖V‖ ≤ ‖V-1‖+1 := by
    conv_lhs => rw [show V = (V-1)+1 by abel]
    simpa using norm_add_le (V-1) (1:A)
  have h₃ : ‖V-1‖ ≤ (‖V-1‖+1)*‖D‖ :=
    h₁.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
  nlinarith [mul_nonneg (norm_nonneg (V-1)) (show 0 ≤ 1/2-‖D‖ by linarith)]

/-- For every sufficiently small defect, the inverse exists and is close to one.
This is the abstract Neumann-series input to the inverse transfer steps. -/
theorem inverse_step [HasSummableGeomSeries A] (D : A) (hD : ‖D‖ ≤ 1/2) :
    ∃ V : A, V*(1+D)=1 ∧ (1+D)*V=1 ∧ ‖V-1‖ ≤ 2*‖D‖ := by
  have H : IsUnit ((1:A)-(-D)) := isUnit_one_sub_of_norm_lt_one (by rw [norm_neg]; linarith)
  rw [sub_neg_eq_add] at H
  obtain ⟨u,hu⟩ := H
  have h₁ : (↑u⁻¹:A)*(1+D)=1 := by rw [← hu]; simp
  have h₂ : (1+D)*(↑u⁻¹:A)=1 := by rw [← hu]; simp
  exact ⟨↑u⁻¹,h₁,h₂,inverse_defect D _ h₁ hD⟩

/-- Every sequence of summable, sufficiently small transfer defects gives
inverse steps whose ordered product converges, with a quantitative error
controlled by twice the original sum. -/
theorem inverse_products [CompleteSpace A] [HasSummableGeomSeries A] (D : ℕ → A)
    (hD : Summable fun n => ‖D n‖) (hsmall : ∀ n, ‖D n‖ ≤ 1/2) :
    ∃ V : ℕ → A, (∀ n, V n*(1+D n)=1 ∧ (1+D n)*V n=1) ∧
      ∃ P : A, Tendsto (orderedPrefix (fun n => V n-1)) atTop (𝓝 P) ∧
        ‖P-1‖ ≤ Real.exp (2*∑' n, ‖D n‖)-1 := by
  choose V hV₁ hV₂ hV₃ using fun n => inverse_step (D n) (hsmall n)
  refine ⟨V,fun n => ⟨hV₁ n,hV₂ n⟩,?_⟩
  have hsum : Summable (fun n => ‖V n-1‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hV₃ (hD.mul_left 2)
  obtain ⟨P,hP,hclose⟩ := prefix_converges (fun n => V n-1) hsum
  refine ⟨P,hP,hclose.trans ?_⟩
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  rw [← hD.tsum_mul_left]
  exact hsum.tsum_le_tsum hV₃ (hD.mul_left 2)
end Products

#print axioms prefix_cauchy
#print axioms prefix_converges
#print axioms inverse_defect
#print axioms inverse_step
#print axioms inverse_products

section PowerDerivatives

/-- Falling factorial coefficient of a complex power. -/
def falling (s : ℂ) : ℕ → ℂ
  | 0 => 1
  | n+1 => falling s n*(s-n)

/-- Exact derivative formula on the positive real axis (all orders).
The negative real part ensures every exponent encountered is nonzero. -/
theorem cpow_iteratedDeriv (s : ℂ) (hs : s.re < 0) (n : ℕ) (x : ℝ) (hx : 0 < x) :
    iteratedDeriv n (fun y : ℝ => (y:ℂ)^s) x =
      falling s n*(x:ℂ)^(s-n) := by
  induction n generalizing x with
  | zero => simp [falling]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv n (fun y : ℝ => (y:ℂ)^s) =ᶠ[𝓝 x]
        (fun y : ℝ => falling s n*(y:ℂ)^(s-n)) :=
      Filter.mem_of_superset (Ioi_mem_nhds hx) (fun y hy => ih y hy)
    rw [heq.deriv_eq]
    have hsn : s-(n:ℂ) ≠ 0 := by
      intro hz
      have h := congrArg Complex.re hz
      simp at h
      have hn : (0:ℝ) ≤ n := by positivity
      linarith
    have H := (hasDerivAt_ofReal_cpow_const hx.ne' hsn).const_mul (falling s n)
    rw [H.deriv, falling]
    push_cast
    rw [show s-(n:ℂ)-1 = s-((n:ℂ)+1) by ring]
    ring

/-- Exact modulus of the all-order derivative for s=-1/2+ia. -/
theorem transfer_power_deriv_norm (a x : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖iteratedDeriv n (fun y : ℝ => (y:ℂ)^((-1/2:ℂ)+(a:ℂ)*Complex.I)) x‖ =
      ‖falling ((-1/2:ℂ)+(a:ℂ)*Complex.I) n‖*x^(-1/2-(n:ℝ)) := by
  have hs : ((-1/2:ℂ)+(a:ℂ)*Complex.I).re < 0 := by norm_num
  rw [cpow_iteratedDeriv _ hs n x hx, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  congr 1
  norm_num

/-- Uniform bounds for falling-factorial coefficients, polynomial in |a|
and hence nonsingular at zero frequency. -/
theorem falling_bound (a : ℝ) (n : ℕ) :
    ‖falling ((-1/2:ℂ)+(a:ℂ)*Complex.I) n‖ ≤ (n+1+|a|)^n := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling]
    have h : ‖(-1/2:ℂ)+(a:ℂ)*Complex.I-(n:ℂ)‖ ≤ (n+1+1+|a| : ℝ) := by
      rw [show (-1/2:ℂ)+(a:ℂ)*Complex.I-(n:ℂ) =
        -((n:ℂ)+1/2)+(a:ℂ)*Complex.I by ring]
      calc
        _ ≤ ‖-((n:ℂ)+1/2)‖+‖(a:ℂ)*Complex.I‖ := norm_add_le _ _
        _ ≤ (n:ℝ)+1/2+|a| := by
          rw [norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
          apply add_le_add_right
          calc
            _ ≤ ‖(n:ℂ)‖+‖(1/2:ℂ)‖ := norm_add_le _ _
            _ = _ := by rw [Complex.norm_natCast, norm_div, norm_one, Complex.norm_two]
        _ ≤ _ := by linarith
    have hb : (n+1+|a| : ℝ) ≤ (n+1+1+|a| : ℝ) := by linarith
    have ih' : ‖falling ((-1/2:ℂ)+(a:ℂ)*Complex.I) n‖ ≤
        (n+1+1+|a|:ℝ)^n :=
      ih.trans (pow_le_pow_left₀ (by positivity) hb n)
    calc
      _ ≤ ‖falling ((-1/2:ℂ)+(a:ℂ)*Complex.I) n‖ *
          ‖(-1/2:ℂ)+(a:ℂ)*Complex.I-(n:ℂ)‖ := norm_mul_le _ _
      _ ≤ (n+1+1+|a|:ℝ)^n*(n+1+1+|a|:ℝ) :=
        mul_le_mul ih' h (norm_nonneg _) (by positivity)
      _ = _ := by push_cast; rw [pow_succ]

/-- Uniform all-order spatial derivative bound for the benchmark complex wave. -/
theorem transfer_power_deriv_bound (a x : ℝ) (hx : 0 < x) (n : ℕ) :
    ‖iteratedDeriv n (fun y : ℝ => (y:ℂ)^((-1/2:ℂ)+(a:ℂ)*Complex.I)) x‖ ≤
      (n+1+|a|)^n * x^(-1/2-(n:ℝ)) := by
  rw [transfer_power_deriv_norm a x hx n]
  exact mul_le_mul_of_nonneg_right (falling_bound a n) (Real.rpow_nonneg hx.le _)

end PowerDerivatives

#print axioms cpow_iteratedDeriv
#print axioms transfer_power_deriv_norm
#print axioms falling_bound
#print axioms transfer_power_deriv_bound


section SincDerivatives
open MeasureTheory intervalIntegral
open scoped Interval

noncomputable def cosMoment (L : ℝ) (n : ℕ) (a : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..L, t^n * iteratedDeriv n Real.cos (a*t)

private theorem cosMoment_cont_integrand (n : ℕ) (a : ℝ) :
    Continuous (fun t : ℝ => t^n * iteratedDeriv n Real.cos (a*t)) :=
  (continuous_id.pow n).mul ((Real.differentiable_iteratedDeriv_cos n).continuous.comp
    (continuous_const.mul continuous_id))

/-- The smooth divided-sine extension at frequency zero is exactly the
cosine integral, for all frequencies. -/
theorem sinc_integral (a L : ℝ) :
    cosMoment L 0 a = L*Real.sinc (a*L) := by
  simp only [cosMoment, pow_zero, one_mul, iteratedDeriv_zero]
  by_cases ha : a=0
  · subst a
    simp
  rw [intervalIntegral.integral_comp_mul_left Real.cos ha, integral_cos,
    mul_zero, Real.sin_zero, sub_zero, smul_eq_mul]
  by_cases hL : L=0
  · simp [hL]
  rw [Real.sinc_of_ne_zero (mul_ne_zero ha hL)]
  field_simp

/-- Uniform derivative-under-the-integral identity for the regularized sine
basis. It is valid even at frequency zero. -/
theorem cosMoment_hasDeriv (L : ℝ) (n : ℕ) (a : ℝ) :
    HasDerivAt (cosMoment L n) (cosMoment L (n+1) a) a := by
  unfold cosMoment
  apply (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ:=volume) (ε:=1) (bound:=fun t : ℝ => |t|^(n+1)) (F:=fun x t => t^n*iteratedDeriv n Real.cos (x*t))
    (F':=fun x t => t^(n+1)*iteratedDeriv (n+1) Real.cos (x*t))
    (by norm_num) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (cosMoment_cont_integrand n x).aestronglyMeasurable
  · exact (cosMoment_cont_integrand n a).intervalIntegrable 0 L
  · exact (cosMoment_cont_integrand (n+1) a).aestronglyMeasurable
  · exact Eventually.of_forall (fun t _ x _ => by
      rw [Real.norm_eq_abs, abs_mul,abs_pow]
      simpa using mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one (n+1) (x*t))
        (pow_nonneg (abs_nonneg t) (n+1)))
  · exact (continuous_abs.pow (n+1)).intervalIntegrable 0 L
  · exact Eventually.of_forall (fun t _ x _ => by
      have H : HasDerivAt (iteratedDeriv n Real.cos)
          (iteratedDeriv (n+1) Real.cos (x*t)) (x*t) := by
        rw [iteratedDeriv_succ]
        exact (Real.differentiable_iteratedDeriv_cos n _).hasDerivAt
      have H' := (H.comp x ((hasDerivAt_id x).mul_const t)).const_mul (t^n)
      convert H' using 1
      simp [pow_succ]
      ring)

theorem sinc_iteratedDeriv_integral (L : ℝ) (n : ℕ) :
    iteratedDeriv n (fun a : ℝ => L*Real.sinc (a*L)) = cosMoment L n := by
  induction n with
  | zero =>
    ext a
    simpa using (sinc_integral a L).symm
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    ext a
    exact (cosMoment_hasDeriv L n a).deriv

/-- All frequency derivatives of the regularized sine are bounded by
L^(n+1), uniformly over every real frequency (including zero).
This implements the key divided-sine device in the transfer estimate. -/
theorem sinc_all_frequency_derivatives (L : ℝ) (hL : 0 ≤ L) (n : ℕ) (a : ℝ) :
    |iteratedDeriv n (fun x : ℝ => L*Real.sinc (x*L)) a| ≤ L^(n+1) := by
  rw [sinc_iteratedDeriv_integral, cosMoment, ← Real.norm_eq_abs]
  have H : ‖∫ t in (0:ℝ)..L, t^n * iteratedDeriv n Real.cos (a*t)‖ ≤
    L^n * |L-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t ht
    rw [Set.uIoc_of_le hL] at ht
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg ht.1.le]
    calc
      _ ≤ t^n*1 := mul_le_mul_of_nonneg_left (Real.abs_iteratedDeriv_cos_le_one n (a*t)) (pow_nonneg ht.1.le n)
      _ ≤ L^n := by simpa using pow_le_pow_left₀ ht.1.le ht.2 n
  rw [sub_zero, abs_of_nonneg hL] at H
  simpa [pow_succ] using H
end SincDerivatives

#print axioms sinc_integral
#print axioms cosMoment_hasDeriv
#print axioms sinc_iteratedDeriv_integral
#print axioms sinc_all_frequency_derivatives


section TaylorRemainders
open Set

/-- Positive-real complex powers are smooth to arbitrary order. -/
theorem cpow_contDiffAt_pos (s : ℂ) (x : ℝ) (hx : 0 < x) (n : WithTop ℕ∞) :
    ContDiffAt ℝ n (fun y : ℝ => (y:ℂ)^s) x := by
  have hl : ContDiffAt ℝ n Real.log x := Real.contDiffAt_log.mpr hx.ne'
  have hlc : ContDiffAt ℝ n (fun y => (Real.log y:ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x hl
  have H : ContDiffAt ℝ n (fun y : ℝ => Complex.exp ((Real.log y:ℂ)*s)) x :=
    (hlc.mul contDiffAt_const).cexp
  apply H.congr_of_eventuallyEq
  refine Filter.mem_of_superset (Ioi_mem_nhds hx) ?_
  intro y hy
  change 0 < y at hy
  change (y:ℂ)^s = Complex.exp ((Real.log y:ℂ)*s)
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_log hy.le]

/-- Cubic Taylor polynomial, unit forward step, with the rigorous
vector-valued remainder estimate from mathlib. -/
theorem taylor_cubic_forward (f : ℝ → ℂ) (x C : ℝ)
    (hf : ∀ t ∈ Icc x (x+1), ContDiffAt ℝ 4 f t)
    (hC : ∀ t ∈ Icc x (x+1), ‖iteratedDeriv 4 f t‖ ≤ C) :
    ‖f (x+1)-(f x+iteratedDeriv 1 f x+iteratedDeriv 2 f x/2+
      iteratedDeriv 3 f x/6)‖ ≤ C/6 := by
  have hlt : x < x+1 := by linarith
  have hcx : x ∈ Icc x (x+1) := ⟨le_rfl,hlt.le⟩
  have hc : ContDiffOn ℝ 4 f (Icc x (x+1)) :=
    fun t ht => (hf t ht).contDiffWithinAt
  have hc' : ∀ t ∈ Icc x (x+1), ‖iteratedDerivWithin 4 f (Icc x (x+1)) t‖ ≤ C := by
    intro t ht
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt) (hf t ht) ht]
    exact hC t ht
  have H := taylor_mean_remainder_bound (n:=3) hlt.le hc (right_mem_Icc.mpr hlt.le) hc'
  have hD (k : ℕ) (hk : k ≤ 4) :
      iteratedDerivWithin k f (Icc x (x+1)) x = iteratedDeriv k f x :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hlt)
      ((hf x hcx).of_le (by exact_mod_cast hk)) hcx
  have hp : taylorWithinEval f 3 (Icc x (x+1)) x (x+1) =
      f x+iteratedDeriv 1 f x+iteratedDeriv 2 f x/2+iteratedDeriv 3 f x/6 := by
    rw [taylor_within_apply]
    norm_num [Finset.sum_range_succ, hD 0 (by decide), hD 1 (by decide), hD 2 (by decide), hD 3 (by decide),
      show x+1-x = 1 by ring, Complex.real_smul]
    <;> ring
  rw [hp] at H
  simpa [show x+1-x = 1 by ring] using H

/-- Cubic Taylor polynomial, unit backward step. Reflection preserves the
fourth-derivative norm and flips the odd-order signs. -/
theorem taylor_cubic_backward (f : ℝ → ℂ) (x C : ℝ)
    (hf : ∀ t ∈ Icc (x-1) x, ContDiffAt ℝ 4 f t)
    (hC : ∀ t ∈ Icc (x-1) x, ‖iteratedDeriv 4 f t‖ ≤ C) :
    ‖f (x-1)-(f x-iteratedDeriv 1 f x+iteratedDeriv 2 f x/2-
      iteratedDeriv 3 f x/6)‖ ≤ C/6 := by
  let g : ℝ → ℂ := fun t => f (-t)
  have Hg : ∀ t ∈ Icc (-x) (-x+1), ContDiffAt ℝ 4 g t := by
    intro t ht
    have hneg : -t ∈ Icc (x-1) x := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    exact (hf (-t) hneg).comp t (contDiffAt_id.neg)
  have Hc : ∀ t ∈ Icc (-x) (-x+1), ‖iteratedDeriv 4 g t‖ ≤ C := by
    intro t ht
    have hneg : -t ∈ Icc (x-1) x := ⟨by linarith [ht.2],by linarith [ht.1]⟩
    dsimp [g]
    rw [iteratedDeriv_comp_neg]
    norm_num
    exact hC (-t) hneg
  have H := taylor_cubic_forward g (-x) C Hg Hc
  dsimp [g] at H
  simp only [iteratedDeriv_comp_neg, neg_neg] at H
  norm_num [Complex.real_smul] at H
  rw [show -1+x=x-1 by ring] at H
  simpa [sub_eq_add_neg, neg_div] using H

noncomputable def wave (a x : ℝ) : ℂ := (x:ℂ)^((-1/2:ℂ)+(a:ℂ)*Complex.I)

/-- Quantitative fourth-derivative envelope on [X-1,X+1] (uniform for
bounded real frequency, including a=0). -/
theorem wave_fourth_bound (a X y : ℝ) (hX : 1 < X) (hy : y ∈ Icc (X-1) (X+1)) :
    ‖iteratedDeriv 4 (wave a) y‖ ≤ (5+|a|)^4*(X-1)^(-9/2:ℝ) := by
  have hypos : 0 < y := lt_of_lt_of_le (by linarith) hy.1
  have H := transfer_power_deriv_bound a y hypos 4
  have H' : ‖iteratedDeriv 4 (wave a) y‖ ≤ (5+|a|)^4*y^(-9/2:ℝ) := by
    convert H using 1 <;> norm_num
  exact H'.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num))
    (by positivity))

/-- Both Taylor remainders of the spatial complex wave are bounded
uniformly by an explicit fourth-derivative envelope. -/
theorem wave_taylor_remainders (a X : ℝ) (hX : 1 < X) :
    let B := (5+|a|)^4*(X-1)^(-9/2:ℝ)/6
    ‖wave a (X+1)-(wave a X+iteratedDeriv 1 (wave a) X+
      iteratedDeriv 2 (wave a) X/2+iteratedDeriv 3 (wave a) X/6)‖ ≤ B ∧
    ‖wave a (X-1)-(wave a X-iteratedDeriv 1 (wave a) X+
      iteratedDeriv 2 (wave a) X/2-iteratedDeriv 3 (wave a) X/6)‖ ≤ B := by
  constructor
  · apply taylor_cubic_forward
    · intro y hy
      exact cpow_contDiffAt_pos _ _ (by linarith [hy.1]) 4
    · intro y hy
      exact wave_fourth_bound a X y hX ⟨by linarith [hy.1],hy.2⟩
  · apply taylor_cubic_backward
    · intro y hy
      exact cpow_contDiffAt_pos _ _ (by linarith [hy.1]) 4
    · intro y hy
      exact wave_fourth_bound a X y hX ⟨hy.1,by linarith [hy.2]⟩

end TaylorRemainders

#print axioms cpow_contDiffAt_pos
#print axioms taylor_cubic_forward
#print axioms taylor_cubic_backward
#print axioms wave_fourth_bound
#print axioms wave_taylor_remainders

end HilbertTransfer
