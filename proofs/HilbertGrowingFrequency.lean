import HilbertExactTransfer
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Set
open scoped Topology Matrix.Norms.Operator
namespace HilbertGrowingFrequency
open HilbertExactTransfer HilbertTransferSummability HilbertJetNorm
set_option maxHeartbeats 1000000

theorem small_nonneg (C b σ A : ℝ) (hC : 0≤C) : 0≤small C b σ A := by
  unfold small K
  positivity

theorem small_mono (C b σ A B : ℝ) (hC : 0≤C) (hA : 0≤A) (hAB : A≤B) :
    small C b σ A≤small C b σ B := by
  unfold small
  have hK : 0≤K σ := by unfold K; positivity
  gcongr

theorem small_window_bound (C b σ : ℝ) (hC : 0≤C) (hb : 1≤b) :
    small C b σ (3*b^(1/8:ℝ))≤(2*(12:ℝ)^12)*C*K σ*14^4*b^(-3/2:ℝ) := by
  have hb0 : 0<b := by linarith
  have hpow : 1≤b^(1/8:ℝ) := Real.one_le_rpow hb (by norm_num)
  have H : (11+3*b^(1/8:ℝ))^4≤14^4*b^(1/2:ℝ) := by
    calc
      _ ≤ (14*b^(1/8:ℝ))^4 := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ = _ := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast,← Real.rpow_mul hb0.le]
        norm_num
  have E : b^(1/2:ℝ)/b^2=b^(-3/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_sub hb0]
    norm_num
  have HK : 0≤K σ := by unfold K; positivity
  unfold small
  calc
    _ ≤ (2*(12:ℝ)^12)*C*K σ*(14^4*b^(1/2:ℝ))/b^2 := by gcongr
    _ = _ := by rw [← E]; ring

theorem window_le (b : ℝ) (hb : 16≤b) : 3*b^(1/8:ℝ)≤b := by
  have hb0 : 0<b := by linarith
  have H1 : 3≤b^(7/8:ℝ) := by
    have H : (16:ℝ)^(1/2:ℝ)≤b^(1/2:ℝ) := Real.rpow_le_rpow (by norm_num) hb (by norm_num)
    have H' : b^(1/2:ℝ)≤b^(7/8:ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [← Real.sqrt_eq_rpow] at H
    have H16 : Real.sqrt 16=4 := by norm_num
    rw [H16] at H
    linarith
  calc
    _ ≤ b^(7/8:ℝ)*b^(1/8:ℝ) := mul_le_mul_of_nonneg_right H1 (by positivity)
    _ = _ := by rw [← Real.rpow_add hb0]; norm_num

theorem exp_error_le (s : ℝ) (hs : 0≤s) (hs' : s≤1/4) : Real.exp (2*s)-1≤4*s := by
  have H := Real.exp_bound_div_one_sub_of_interval (show 0≤2*s by positivity) (show 2*s<1 by linarith)
  have hd : 0<1-2*s := by linarith
  have HH : 1/(1-2*s)≤1+4*s := by
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hs (show 0≤1-4*s by linarith)]
  linarith [H.trans HH]

/-- For a fixed coefficient σ, the product construction works on the whole
growing window, and the error at each frequency has the sharper local polynomial bound. -/
theorem growing_products (σ : ℝ) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ b : ℝ in atTop,
      (∀ k, ContDiffOn ℝ 5 (P b σ k) (Ioo (-(3*b^(1/8:ℝ))) (3*b^(1/8:ℝ)))) ∧
      (∀ a, |a|≤2*b^(1/8:ℝ) → jet5 (P b σ 0-1) a≤C*(12+|a|)^4/b^2) ∧
      (∀ a, |a|≤2*b^(1/8:ℝ) → Tendsto (fun k => P b σ k a) atTop (𝓝 1)) ∧
      (∀ k a, |a|≤2*b^(1/8:ℝ) → state b σ (k+1) a=HilbertTransferMatrix.T a σ (b+k)*state b σ k a) := by
  obtain ⟨C,hC,H⟩ := transfer_products
  let Q := (2*(12:ℝ)^12)*C*K σ
  have hQ : 0≤Q := by dsimp [Q,K]; positivity
  have Ht : Tendsto (fun b : ℝ => Q*14^4*b^(-3/2:ℝ)) atTop (𝓝 0) := by
    have H := tendsto_rpow_neg_atTop (show 0<(3/2:ℝ) by norm_num)
    simpa only [neg_div, mul_zero] using H.const_mul (Q*14^4)
  refine ⟨4*Q,by positivity,?_⟩
  filter_upwards [(eventually_ge_atTop (max 16 (2*|σ|))), (tendsto_order.mp Ht).2 (1/4) (by norm_num)] with b hb hsmall
  have hb16 : 16≤b := (le_max_left _ _).trans hb
  have hb2 : 2≤b := by linarith
  have hσ : |σ|≤b/2 := by linarith [(le_max_right (16:ℝ) (2*|σ|)).trans hb]
  let A := 3*b^(1/8:ℝ)
  have hA : 0<A := by dsimp [A]; positivity
  have hAb : A≤b := window_le b hb16
  have hs : small C b σ A≤1/4 := (small_window_bound C b σ hC (by linarith)).trans hsmall.le
  have Hglobal := H b σ A hb2 hσ hA hAb (hs.trans (by norm_num))
  refine ⟨Hglobal.1,fun a ha => ?_,fun a ha => ?_,fun k a ha => ?_⟩
  · let B := 1+|a|
    have hbpow : 1≤b^(1/8:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    have hBA : B≤A := by dsimp [A,B]; linarith
    have hbB : 0<B := by dsimp [B]; positivity
    have hsa : small C b σ B≤1/4 := (small_mono C b σ B A hC hbB.le hBA).trans hs
    have Hlocal := H b σ B hb2 hσ hbB (hBA.trans hAb) (hsa.trans (by norm_num))
    have Hlocala := Hlocal.2.1 a (by dsimp [B]; linarith)
    calc
      _ ≤ Real.exp (2*small C b σ B)-1 := Hlocala
      _ ≤ 4*small C b σ B := exp_error_le _ (small_nonneg C b σ B hC) hsa
      _ = _ := by dsimp [small,Q,B]; ring
  · apply Hglobal.2.2.1 a
    dsimp [A]
    have H : 0<b^(1/8:ℝ) := by positivity
    linarith
  · apply Hglobal.2.2.2 k a
    dsimp [A]
    have H : 0<b^(1/8:ℝ) := by positivity
    linarith

#print axioms small_window_bound
#print axioms window_le
#print axioms growing_products
end HilbertGrowingFrequency
