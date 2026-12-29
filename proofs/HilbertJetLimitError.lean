import HilbertJetUniform

open Filter Set Finset
open scoped Topology
namespace HilbertJetLimitError
open HilbertJetNorm HilbertJetAlgebra HilbertJetProducts HilbertJetUniform
set_option maxHeartbeats 1000000

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A] [CompleteSpace A]

theorem prefLimit_error (E : ℕ→ℝ→A) (s : Set ℝ) (ho : IsOpen s)
    (hE : ∀ n x, x∈s → ContDiffAt ℝ 5 (E n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hbound : ∀ n x, x∈s → jet5 (E n) x≤c n)
    (x : ℝ) (hx : x∈s) :
    jet5 (prefLimit E 0-1) x≤Real.exp (∑' k,c k)-1 := by
  have Hlim := pref_limit_jet E s ho hE c hc hsum hbound
  have hF : ContDiffAt ℝ 5 (prefLimit E 0) x := Hlim.2.contDiffAt (ho.mem_nhds hx)
  have Hm (m : ℕ) (hm : m≤5) :
      Tendsto (fun n => ‖iteratedDeriv m (pref E n-1) x‖/(m.factorial:ℝ)) atTop
        (𝓝 (‖iteratedDeriv m (prefLimit E 0-1) x‖/(m.factorial:ℝ))) := by
    have Ht := (pref_uniform E s hE c hc hsum hbound m hm).tendsto_at hx
    rw [← Hlim.1 m hm hx] at Ht
    have H := ((Ht.sub_const (iteratedDeriv m (1:ℝ→A) x)).norm.div_const (m.factorial:ℝ))
    have E1 (n : ℕ) := iteratedDeriv_sub ((prefix_smooth E x (fun k => hE k x hx) n).of_le (show (m:WithTop ℕ∞)≤5 by exact_mod_cast hm)) (show ContDiffAt ℝ m (1:ℝ→A) x from contDiffAt_const)
    have E2 := iteratedDeriv_sub (hF.of_le (show (m:WithTop ℕ∞)≤5 by exact_mod_cast hm)) (show ContDiffAt ℝ m (1:ℝ→A) x from contDiffAt_const)
    simp only [E1,E2]
    exact H
  have Hsum : Tendsto (fun n => jet5 (pref E n-1) x) atTop (𝓝 (jet5 (prefLimit E 0-1) x)) := by
    unfold jet5
    exact tendsto_finset_sum _ (fun m hm => Hm m (by have H := mem_range.mp hm; omega))
  apply le_of_tendsto' Hsum
  intro n
  apply (prefix_error E x (fun k => hE k x hx) n).trans
  apply sub_le_sub_right
  apply Real.exp_le_exp.mpr
  exact (sum_le_sum (fun k hk => hbound k x hx)).trans (hsum.sum_le_tsum _ (fun k hk => hc k))

section Inv
variable [HasSummableGeomSeries A]

noncomputable def invDefects (D : ℕ→ℝ→A) : ℕ→ℝ→A := fun n => inverseStep (D n)-1

theorem inverse_prod_limit (D : ℕ→ℝ→A) (s : Set ℝ) (ho : IsOpen s)
    (hD : ∀ n x, x∈s → ContDiffAt ℝ 5 (D n) x) (c : ℕ→ℝ)
    (hc : ∀ n,0≤c n) (hsum : Summable c) (hsmall : ∀ n,c n≤1/2)
    (hbound : ∀ n x, x∈s → jet5 (D n) x≤c n) :
    (∀ m≤5, TendstoUniformlyOn (fun n => iteratedDeriv m (pref (invDefects D) n))
      (iteratedDeriv m (prefLimit (invDefects D) 0)) atTop s) ∧
    ContDiffOn ℝ 5 (prefLimit (invDefects D) 0) s ∧
    ∀ x∈s, jet5 (prefLimit (invDefects D) 0-1) x≤Real.exp (2*∑' k,c k)-1 := by
  let E := invDefects D
  have hE (n : ℕ) (x : ℝ) (hx : x∈s) : ContDiffAt ℝ 5 (E n) x :=
    (inverseStep_smooth (D n) x (hD n x hx) ((hbound n x hx).trans (hsmall n))).sub contDiffAt_const
  have Hbound (n : ℕ) (x : ℝ) (hx : x∈s) : jet5 (E n) x≤(2:ℝ)*c n :=
    (inverseStep_error (D n) x (hD n x hx) ((hbound n x hx).trans (hsmall n))).trans
      (mul_le_mul_of_nonneg_left (hbound n x hx) (by norm_num))
  have HS := hsum.mul_left 2
  have HC (n : ℕ) : 0≤(2:ℝ)*c n := mul_nonneg (by norm_num) (hc n)
  have Hlim := pref_limit_jet E s ho hE _ HC HS Hbound
  refine ⟨?_,Hlim.2,fun x hx => ?_⟩
  · intro m hm
    have H := pref_uniform E s hE _ HC HS Hbound m hm
    exact H.congr_right (fun x hx => (Hlim.1 m hm hx).symm)
  · have H := prefLimit_error E s ho hE _ HC HS Hbound x hx
    rw [tsum_mul_left] at H
    exact H

end Inv

#print axioms prefLimit_error
#print axioms inverse_prod_limit
end HilbertJetLimitError
