import HilbertJetAlgebra

open Filter Set Finset
open scoped Topology
namespace HilbertJetProducts
open HilbertJetNorm HilbertJetAlgebra
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

noncomputable def pref (E : ℕ→ℝ→A) : ℕ→ℝ→A
  | 0 => 1
  | n+1 => pref E n * (1+E n)

theorem prefix_smooth (E : ℕ→ℝ→A) (x : ℝ) (hE : ∀ n, ContDiffAt ℝ 5 (E n) x) (n : ℕ) :
    ContDiffAt ℝ 5 (pref E n) x := by
  induction n with
  | zero => exact contDiffAt_const
  | succ n ih => exact ih.mul (contDiffAt_const.add (hE n))

theorem prefix_norm (E : ℕ→ℝ→A) (x : ℝ) (hE : ∀ n, ContDiffAt ℝ 5 (E n) x) (n : ℕ) :
    jet5 (pref E n) x≤Real.exp (∑ k∈range n,jet5 (E k) x) := by
  induction n with
  | zero =>
    change jet5 (fun _ : ℝ => (1:A)) x≤_
    rw [jet5_one]
    simp
  | succ n ih =>
    rw [pref,sum_range_succ,Real.exp_add]
    have H : jet5 (1+E n) x≤Real.exp (jet5 (E n) x) := by
      refine (jet5_add 1 (E n) x contDiffAt_const (hE n)).trans ?_
      rw [show (1:ℝ→A)=(fun _ => 1) by rfl,jet5_one]
      simpa [add_comm] using Real.add_one_le_exp (jet5 (E n) x)
    exact (jet5_mul _ _ x (prefix_smooth E x hE n) (contDiffAt_const.add (hE n))).trans
      (mul_le_mul ih H (jet5_nonneg _ _) (Real.exp_nonneg _))

theorem prefix_error (E : ℕ→ℝ→A) (x : ℝ) (hE : ∀ n, ContDiffAt ℝ 5 (E n) x) (n : ℕ) :
    jet5 (pref E n-1) x≤Real.exp (∑ k∈range n,jet5 (E k) x)-1 := by
  induction n with
  | zero =>
    have E0 : pref E 0-(1:ℝ→A)=(fun _ => 0) := by funext z; simp [pref]
    rw [E0,jet5_const]
    simp
  | succ n ih =>
    rw [pref,sum_range_succ,Real.exp_add]
    have he : pref E n*(1+E n)-1=(pref E n-1)+pref E n*E n := by noncomm_ring
    rw [he]
    calc
      _ ≤ jet5 (pref E n-1) x+jet5 (pref E n*E n) x :=
        jet5_add _ _ x ((prefix_smooth E x hE n).sub contDiffAt_const) ((prefix_smooth E x hE n).mul (hE n))
      _ ≤ (Real.exp (∑ k∈range n,jet5 (E k) x)-1)+
          Real.exp (∑ k∈range n,jet5 (E k) x)*jet5 (E n) x :=
        add_le_add ih ((jet5_mul _ _ x (prefix_smooth E x hE n) (hE n)).trans
          (mul_le_mul_of_nonneg_right (prefix_norm E x hE n) (jet5_nonneg _ _)))
      _ = Real.exp (∑ k∈range n,jet5 (E k) x)*(1+jet5 (E n) x)-1 := by ring
      _ ≤ _ := sub_le_sub_right
        (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (jet5 (E n) x)]) (Real.exp_nonneg _)) _

theorem prefix_delta (E : ℕ→ℝ→A) (x : ℝ) (hE : ∀ n, ContDiffAt ℝ 5 (E n) x)
    (n : ℕ) :
    jet5 (pref E (n+1)-pref E n) x≤Real.exp (∑ k∈range n,jet5 (E k) x)*jet5 (E n) x := by
  rw [pref,show pref E n*(1+E n)-pref E n=pref E n*E n by noncomm_ring]
  exact (jet5_mul _ _ x (prefix_smooth E x hE n) (hE n)).trans
    (mul_le_mul_of_nonneg_right (prefix_norm E x hE n) (jet5_nonneg _ _))

section Inverse
variable [HasSummableGeomSeries A]

noncomputable def inverseStep (D : ℝ→A) : ℝ→A := fun y => Ring.inverse (1+D y)

theorem inverseStep_unit (D : ℝ→A) (x : ℝ) (hsmall : jet5 D x≤1/2) : IsUnit (1+D x) := by
  have H := norm_le_jet5 D x
  have hlt : ‖-D x‖<1 := by rw [norm_neg]; linarith
  simpa using isUnit_one_sub_of_norm_lt_one hlt

theorem inverseStep_smooth (D : ℝ→A) (x : ℝ) (hD : ContDiffAt ℝ 5 D x) (hsmall : jet5 D x≤1/2) :
    ContDiffAt ℝ 5 (inverseStep D) x := by
  obtain ⟨u,hu⟩ := inverseStep_unit D x hsmall
  have H := contDiffAt_ringInverse (𝕜:=ℝ) (n:=5) u
  rw [hu] at H
  exact H.comp x (contDiffAt_const.add hD)

theorem inverseStep_error (D : ℝ→A) (x : ℝ) (hD : ContDiffAt ℝ 5 D x) (hsmall : jet5 D x≤1/2) :
    jet5 (inverseStep D-1) x≤2*jet5 D x := by
  have H := norm_le_jet5 D x
  have hlt : ‖D x‖<1 := by linarith
  have Hev : ∀ᶠ y in 𝓝 x, ‖D y‖<1 := hD.continuousAt.norm.eventually_lt continuousAt_const hlt
  apply jet5_inverse_defect D (inverseStep D) x hD (inverseStep_smooth D x hD hsmall) _ hsmall
  filter_upwards [Hev] with y hy
  change Ring.inverse (1+D y)*(1+D y)=1
  exact Ring.inverse_mul_cancel _ (by simpa using isUnit_one_sub_of_norm_lt_one (show ‖-D y‖<1 by simpa))

end Inverse

#print axioms prefix_norm
#print axioms prefix_error
#print axioms prefix_delta
#print axioms inverseStep_smooth
#print axioms inverseStep_error
end HilbertJetProducts
