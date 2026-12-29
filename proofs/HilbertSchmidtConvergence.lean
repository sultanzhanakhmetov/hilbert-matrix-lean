import HilbertSchmidtNorm

open Filter Set
open scoped Topology InnerProductSpace
namespace HilbertSchmidtConvergence
open HilbertSchmidtCore HilbertSchmidtAdjoint HilbertSchmidtNorm
set_option maxHeartbeats 1000000

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
variable {ι : Type*}

structure HSConv (b : ι→V) (A : ℕ→V→L[ℝ] V) (a : V→L[ℝ] V) : Prop where
  term : ∀ n, IsHS b (A n)
  limit : IsHS b a
  conv : Tendsto (fun n => hsNorm b (A n-a)) atTop (𝓝 0)

theorem HSConv.const (b : ι→V) (a : V→L[ℝ] V) (ha : IsHS b a) :
    HSConv b (fun _ => a) a := ⟨fun _ => ha,ha,by simpa [hsNorm_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))⟩

theorem HSConv.add {b : ι→V} {A B : ℕ→V→L[ℝ] V} {a c : V→L[ℝ] V}
    (hA : HSConv b A a) (hB : HSConv b B c) : HSConv b (fun n => A n+B n) (a+c) := by
  refine ⟨fun n => hs_add b _ _ (hA.term n) (hB.term n),hs_add b _ _ hA.limit hB.limit,?_⟩
  apply squeeze_zero' (Eventually.of_forall (fun _ => hsNorm_nonneg _ _)) ?_ (by simpa using hA.conv.add hB.conv)
  filter_upwards with n
  rw [show A n+B n-(a+c)=(A n-a)+(B n-c) by abel]
  exact hsNorm_add b _ _ (hs_sub b _ _ (hA.term n) hA.limit) (hs_sub b _ _ (hB.term n) hB.limit)

theorem HSConv.smul {b : ι→V} {A : ℕ→V→L[ℝ] V} {a : V→L[ℝ] V} (hA : HSConv b A a) (r : ℝ) :
    HSConv b (fun n => r • A n) (r • a) := by
  refine ⟨fun n => hs_smul b _ (hA.term n) r,hs_smul b _ hA.limit r,?_⟩
  have H := hA.conv.const_mul |r|
  simp only [mul_zero] at H
  apply H.congr
  intro n
  rw [← smul_sub,hsNorm_smul b _ (hs_sub b _ _ (hA.term n) hA.limit)]

theorem HSConv.sub {b : ι→V} {A B : ℕ→V→L[ℝ] V} {a c : V→L[ℝ] V}
    (hA : HSConv b A a) (hB : HSConv b B c) : HSConv b (fun n => A n-B n) (a-c) := by
  simpa [sub_eq_add_neg] using hA.add (hB.smul (-1))

theorem HSConv.adjoint {b : HilbertBasis ι ℝ V} {A : ℕ→V→L[ℝ] V} {a : V→L[ℝ] V} (hA : HSConv b A a) :
    HSConv b (fun n => (A n).adjoint) a.adjoint := by
  refine ⟨fun n => hs_adjoint b _ (hA.term n),hs_adjoint b _ hA.limit,?_⟩
  apply hA.conv.congr
  intro n
  rw [← map_sub,hsNorm_adjoint b _ (hs_sub b _ _ (hA.term n) hA.limit)]

theorem HSConv.mul_left {b : ι→V} {A C : ℕ→V→L[ℝ] V} {a c : V→L[ℝ] V}
    (hA : HSConv b A a) (K : ℝ) (hK : 0≤K) (hC : ∀ n, ‖C n‖≤K)
    (hstrong : ∀ x, Tendsto (fun n => C n x) atTop (𝓝 (c x))) :
    HSConv b (fun n => C n*A n) (c*a) := by
  refine ⟨fun n => hs_left b _ _ (hA.term n),hs_left b _ _ hA.limit,?_⟩
  have H1 := hA.conv.const_mul K
  have H2 := hsNorm_strong_left b a hA.limit (fun n => C n-c) (K+‖c‖)
    (by positivity) (fun n => (norm_sub_le _ _).trans (add_le_add_right (hC n) _))
    (fun x => by simpa only [ContinuousLinearMap.sub_apply,sub_self] using (hstrong x).sub_const (c x))
  have HH := H1.add H2
  simp only [mul_zero,add_zero] at HH
  apply squeeze_zero' (Eventually.of_forall (fun _ => hsNorm_nonneg _ _)) ?_ HH
  filter_upwards with n
  have E : C n*A n-c*a=C n*(A n-a)+(C n-c)*a := by noncomm_ring
  rw [E]
  refine (hsNorm_add b _ _ (hs_left b _ _ (hs_sub b _ _ (hA.term n) hA.limit)) (hs_left b _ _ hA.limit)).trans ?_
  apply add_le_add_right _ _
  exact (hsNorm_left b _ _ (hs_sub b _ _ (hA.term n) hA.limit)).trans
    (mul_le_mul_of_nonneg_right (hC n) (hsNorm_nonneg _ _))

theorem HSConv.mul_right {b : HilbertBasis ι ℝ V} {A C : ℕ→V→L[ℝ] V} {a c : V→L[ℝ] V}
    (hA : HSConv b A a) (K : ℝ) (hK : 0≤K) (hC : ∀ n, ‖C n‖≤K)
    (hstrong : ∀ x, Tendsto (fun n => (C n).adjoint x) atTop (𝓝 (c.adjoint x))) :
    HSConv b (fun n => A n*C n) (a*c) := by
  have H := hA.adjoint.mul_left (C:=fun n => (C n).adjoint) K hK
    (fun n => by rw [ContinuousLinearMap.adjoint.norm_map]; exact hC n) hstrong
  simpa [ContinuousLinearMap.mul_def,ContinuousLinearMap.adjoint_comp] using H.adjoint

#print axioms HSConv.add
#print axioms HSConv.adjoint
#print axioms HSConv.mul_left
#print axioms HSConv.mul_right
end HilbertSchmidtConvergence
