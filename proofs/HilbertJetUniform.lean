import HilbertJetProducts
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.UniformSpace.UniformApproximation

open Filter Set Finset
open scoped Topology
namespace HilbertJetUniform
open HilbertJetNorm HilbertJetAlgebra HilbertJetProducts
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]

theorem pref_diff_bound (E : ℕ→ℝ→A) (s : Set ℝ)
    (hE : ∀ n x, x∈s → ContDiffAt ℝ 5 (E n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hbound : ∀ n x, x∈s → jet5 (E n) x≤c n)
    (m n : ℕ) (hm : m≤5) (x : ℝ) (hx : x∈s) :
    ‖iteratedDeriv m (pref E (n+1)) x-iteratedDeriv m (pref E n) x‖≤
      (m.factorial:ℝ)*Real.exp (∑' k,c k)*c n := by
  have h1 : ContDiffAt ℝ m (pref E (n+1)) x :=
    (prefix_smooth E x (fun i => hE i x hx) _).of_le (by exact_mod_cast hm)
  have h2 : ContDiffAt ℝ m (pref E n) x :=
    (prefix_smooth E x (fun i => hE i x hx) _).of_le (by exact_mod_cast hm)
  rw [← iteratedDeriv_sub h1 h2]
  apply (jet5_deriv_le _ _ _ hm).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (prefix_delta E x (fun i => hE i x hx) n).trans ?_
  apply mul_le_mul
  · apply Real.exp_le_exp.mpr
    exact (sum_le_sum (fun k hk => hbound k x hx)).trans (hsum.sum_le_tsum _ (fun i hi => hc i))
  · exact hbound n x hx
  · exact jet5_nonneg _ _
  · positivity

noncomputable def prefLimit (E : ℕ→ℝ→A) (m : ℕ) (x : ℝ) : A :=
  iteratedDeriv m (pref E 0) x+
  ∑' n : ℕ, (iteratedDeriv m (pref E (n+1)) x-iteratedDeriv m (pref E n) x)

theorem telescope_delta (f : ℕ→A) (n : ℕ) :
    f 0+(∑ k∈range n,(f (k+1)-f k))=f n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,← add_assoc,ih]; abel

theorem pref_uniform (E : ℕ→ℝ→A) (s : Set ℝ)
    (hE : ∀ n x, x∈s → ContDiffAt ℝ 5 (E n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hbound : ∀ n x, x∈s → jet5 (E n) x≤c n)
    (m : ℕ) (hm : m≤5) :
    TendstoUniformlyOn (fun n => iteratedDeriv m (pref E n)) (prefLimit E m) atTop s := by
  let F := fun n x => iteratedDeriv m (pref E (n+1)) x-iteratedDeriv m (pref E n) x
  have H := tendstoUniformlyOn_tsum_nat (f:=F) (s:=s)
    (hsum.mul_left ((m.factorial:ℝ)*Real.exp (∑' k,c k)))
    (fun n x hx => pref_diff_bound E s hE c hc hsum hbound m n hm x hx)
  rw [Metric.tendstoUniformlyOn_iff] at H ⊢
  intro ε hε
  filter_upwards [H ε hε] with n hn x hx
  have HE := telescope_delta (fun k => iteratedDeriv m (pref E k) x) n
  rw [← HE]
  unfold prefLimit
  rw [dist_add_left]
  exact hn x hx

theorem iterated_smooth_cont (f : ℝ→A) (x : ℝ) (m : ℕ) (hf : ContDiffAt ℝ 5 f x) (hm : m≤5) :
    ContinuousAt (iteratedDeriv m f) x := by
  have H : ContDiffAt ℝ 0 (iteratedFDeriv ℝ m f) x := hf.iteratedFDeriv_right (by rw [zero_add]; exact_mod_cast hm)
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) A).symm.continuous.continuousAt.comp H.continuousAt

theorem iterated_smooth_deriv (f : ℝ→A) (x : ℝ) (m : ℕ) (hf : ContDiffAt ℝ 5 f x) (hm : m<5) :
    HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f x) x := by
  rw [iteratedDeriv_succ]
  apply DifferentiableAt.hasDerivAt
  have H : ContDiffAt ℝ 1 (iteratedFDeriv ℝ m f) x := hf.iteratedFDeriv_right (by exact_mod_cast (show 1+m≤5 by omega))
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin m) A).symm.differentiable.differentiableAt.comp x (H.differentiableAt (by norm_num))

theorem pref_limit_jet (E : ℕ→ℝ→A) (s : Set ℝ) (ho : IsOpen s)
    (hE : ∀ n x, x∈s → ContDiffAt ℝ 5 (E n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hbound : ∀ n x, x∈s → jet5 (E n) x≤c n) :
    (∀ m≤5, Set.EqOn (iteratedDeriv m (prefLimit E 0)) (prefLimit E m) s) ∧
    ContDiffOn ℝ 5 (prefLimit E 0) s := by
  have Huni (m : ℕ) (hm : m≤5) := pref_uniform E s hE c hc hsum hbound m hm
  have Hd (m : ℕ) (hm : m<5) (x : ℝ) (hx : x∈s) :
      HasDerivAt (prefLimit E m) (prefLimit E (m+1) x) x :=
    hasDerivAt_of_tendstoUniformlyOn ho (Huni (m+1) (by omega))
      (Eventually.of_forall (fun n y hy => iterated_smooth_deriv _ y m (prefix_smooth E y (fun k => hE k y hy) n) hm))
      (fun y hy => (Huni m (by omega)).tendsto_at hy) hx
  have Heq (m : ℕ) (hm : m≤5) : Set.EqOn (iteratedDeriv m (prefLimit E 0)) (prefLimit E m) s := by
    induction m with
    | zero => intro x hx; rfl
    | succ m ih =>
      intro x hx
      have H : iteratedDeriv m (prefLimit E 0)=ᶠ[𝓝 x] prefLimit E m :=
        Filter.mem_of_superset (ho.mem_nhds hx) (ih (by omega))
      rw [iteratedDeriv_succ,H.deriv_eq,(Hd m (by omega) x hx).deriv]
  refine ⟨Heq,?_⟩
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (n:=5) ho.uniqueDiffOn).2
  constructor
  · intro m hm
    have H : ContinuousOn (prefLimit E m) s := (Huni m hm).continuousOn
      (Eventually.of_forall (fun n x hx => (iterated_smooth_cont _ x m (prefix_smooth E x (fun k => hE k x hx) n) hm).continuousWithinAt))
    exact H.congr (fun x hx => ((iteratedDerivWithin_of_isOpen ho hx).trans (Heq m hm hx)))
  · intro m hm
    have H : DifferentiableOn ℝ (prefLimit E m) s := fun x hx => (Hd m hm x hx).differentiableAt.differentiableWithinAt
    exact H.congr (fun x hx => (iteratedDerivWithin_of_isOpen ho hx).trans (Heq m (by omega) hx))

#print axioms pref_diff_bound
#print axioms pref_uniform
#print axioms pref_limit_jet
end HilbertJetUniform
