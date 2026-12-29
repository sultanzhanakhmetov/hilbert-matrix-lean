import HilbertTransferSummability
import HilbertTailProducts

open Filter Set
open scoped Topology Matrix.Norms.Operator
namespace HilbertExactTransfer
open HilbertTransferMatrix HilbertTransferSummability HilbertMatrixJet HilbertJetNorm HilbertTailProducts HilbertJetProducts HilbertJetLimitError HilbertInverseBasis HilbertAnalytic
set_option maxHeartbeats 1000000

noncomputable def Dseq (b σ : ℝ) (k : ℕ) (a : ℝ) : Mat := D b a σ (b+k)

noncomputable def P (b σ : ℝ) (k : ℕ) : ℝ→Mat := tailProduct (Dseq b σ) k

noncomputable def state (b σ : ℝ) (k : ℕ) (a : ℝ) : Mat := U b a (b+k)*P b σ k a

noncomputable def small (C b σ A : ℝ) := (2*(12:ℝ)^12)*C*K σ*(11+A)^4/b^2

theorem dplus_pos (σ X : ℝ) (hX : 2≤X) (hσ : |σ|≤X/2) : 0<dplus σ X := by
  have HH := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
  rw [sq_abs] at HH
  unfold dplus
  nlinarith

theorem frequency_ok (X A a : ℝ) (hX : 2≤X) (hA : 0<A) (hAX : A≤X) (ha : |a|<A) :
    |a*Real.log (1+1/X)|≤1 := by
  have hstep := log_step_bounds X (by linarith)
  have hlog : 0≤Real.log (1+1/X) := Real.log_nonneg (le_add_of_nonneg_right (by positivity : 0≤1/X))
  rw [abs_mul,abs_of_nonneg hlog]
  calc
    _ ≤ A*(1/X) := mul_le_mul ha.le hstep.2 hlog (by linarith)
    _ ≤ X*(1/X) := mul_le_mul_of_nonneg_right hAX (by positivity)
    _ = 1 := by field_simp

theorem U_next_right_inverse (b a X : ℝ) (hb : 0<b) (hX : 1≤X)
    (ha : |a*Real.log (1+1/X)|≤1) :
    U b a (X+1)*inverseBasis X (Real.log (X/b)) (Real.log (1+1/X)) a=1 := by
  have hXp : 0<X := by linarith
  have hh : 0<Real.log (1+1/X) := (by positivity : 0<1/(X+1)).trans_le (log_step_bounds X hX).1
  rw [U_next_eq b a X hb hXp, inverseBasis_eq _ _ _ _ hXp hh ha]
  apply Matrix.mul_nonsing_inv
  rw [basis_det _ _ _ _ hXp]
  have hs : 0<Real.sinc (a*Real.log (1+1/X)) := lt_of_lt_of_le (by norm_num) (sinc_ge_half ha)
  exact IsUnit.mk0 _ (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hh.ne' hs.ne')) (Real.sqrt_ne_zero'.mpr (by positivity)))

theorem transfer_products :
    ∃ C : ℝ, 0≤C ∧ ∀ b σ A : ℝ, 2≤b → |σ|≤b/2 → 0<A → A≤b → small C b σ A≤1/2 →
      (∀ k, ContDiffOn ℝ 5 (P b σ k) (Ioo (-A) A)) ∧
      (∀ a, |a|<A → jet5 (P b σ 0-1) a≤Real.exp (2*small C b σ A)-1) ∧
      (∀ a, |a|<A → Tendsto (fun k => P b σ k a) atTop (𝓝 1)) ∧
      (∀ k a, |a|<A → state b σ (k+1) a=T a σ (b+k)*state b σ k a) := by
  obtain ⟨C,hC,H⟩ := D_tail_majorized
  refine ⟨C,hC,?_⟩
  intro b σ A hb hσ hA hAb hsmall
  let s := Ioo (-A) A
  let c := majorant C b σ A
  obtain ⟨hc,hsum,Hsum⟩ := majorant_sum C b σ A hC hb hA.le
  have Hsm (k : ℕ) : c k≤1/2 :=
    (hsum.le_tsum k (fun i hi => hc i)).trans (Hsum.trans hsmall)
  have hD (n : ℕ) (x : ℝ) (hx : x∈s) : ContDiffAt ℝ 5 (Dseq b σ n) x :=
    (H b σ A hb hσ hA hAb n x (abs_lt.mpr hx)).1
  have hbound (n : ℕ) (x : ℝ) (hx : x∈s) : jet5 (Dseq b σ n) x≤c n :=
    (H b σ A hb hσ hA hAb n x (abs_lt.mpr hx)).2
  have Hlim (k : ℕ) := tail_limits (Dseq b σ) s isOpen_Ioo hD c hc hsum Hsm hbound k
  refine ⟨fun k => (Hlim k).2.1,fun a ha => ?_,fun a ha => ?_,fun k a ha => ?_⟩
  · have H0 := (Hlim 0).2.2 a (abs_lt.mp ha)
    simp only [zero_add] at H0
    exact H0.trans (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left Hsum (by norm_num))) _)
  · exact tailProduct_close (Dseq b σ) s isOpen_Ioo hD c hc hsum Hsm hbound a (abs_lt.mp ha)
  · have Hrec := tailProduct_step (Dseq b σ) s isOpen_Ioo hD c hc hsum Hsm hbound k a (abs_lt.mp ha)
    change (1+D b a σ (b+k))*P b σ k a=P b σ (k+1) a at Hrec
    let X := b+(k:ℝ)
    have hb0 : 0<b := by linarith
    have hx : 2≤X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hbx : b≤X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) k]
    have hs : |σ|≤X/2 := by linarith
    have ha' := frequency_ok X A a hx hA (hAb.trans hbx) ha
    have Ht := transfer_identity b a σ X hb0 hx (dplus_pos σ X hx hs).ne' ha'
    have Hi := U_next_right_inverse b a X hb0 (by linarith) ha'
    unfold state
    push_cast
    rw [show b+((k:ℝ)+1)=X+1 by dsimp [X]; ring,← Hrec,Ht]
    rw [← mul_assoc,← mul_assoc,← mul_assoc,Hi,one_mul]
    simp [X,mul_assoc]

#print axioms U_next_right_inverse
#print axioms transfer_products
end HilbertExactTransfer
