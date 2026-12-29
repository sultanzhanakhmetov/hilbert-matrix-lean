import HilbertResidualSmooth
import HilbertLocalProduct

open Filter Set
open scoped Topology
namespace HilbertTransferDefectBound
open HilbertMixedResidual HilbertRealResidual HilbertInverseBasis HilbertResidualSmooth HilbertLocalProduct
set_option maxHeartbeats 1000000

noncomputable def residual (d : Bool) (b σ X : ℝ) : ℝ→ℝ :=
  if d then divResidual b σ X else reResidual b σ X

theorem residual_bound (d : Bool) (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X)
    (hσ : |σ|≤X-1) (l : ℕ) (hl : l≤5) :
    |iteratedDeriv l (residual d b σ X) a|≤
      (1/4+σ^2+1/3+2^(9/2:ℝ))*M b a X*X^(-5/2:ℝ) := by
  cases d
  · exact reResidual_bound b a σ X hb hX hσ l hl
  · exact divResidual_bound b a σ X hb hX hσ l hl

theorem residual_smooth (d : Bool) (b σ X : ℝ) (hX : 0<X) :
    ContDiff ℝ (⊤ : ℕ∞) (residual d b σ X) := by
  cases d
  · exact reResidual_smooth b σ X hX
  · exact divResidual_smooth b σ X

noncomputable def transferEntry (d : Bool) (b σ X : ℝ) (i : Fin 2) (a : ℝ) :=
  let L := Real.log (X/b)
  let h := Real.log (1+1/X)
  (1/((X+1/2)^2-σ^2))*(inverseBasis X L h a i 0*residual d b σ X a)

theorem transferEntry_bound_raw :
    ∃ C : ℝ, 0≤C ∧ ∀ (b σ X a : ℝ), 0<b → b≤X → 2≤X → |σ|≤X/2 →
      |a*Real.log (1+1/X)|≤1 → ∀ d i (m : ℕ), m≤5 →
      |iteratedDeriv m (transferEntry d b σ X i) a|≤
      C*(1/4+σ^2+1/3+2^(9/2:ℝ))*M b a X*(1+Real.log (X/b))^6/X^3 := by
  obtain ⟨C,hC,H⟩ := inverseBasis_bound
  refine ⟨64*C,by positivity,?_⟩
  intro b σ X a hb hbX hX hσ ha d i m hm
  let L := Real.log (X/b)
  let h := Real.log (1+1/X)
  let F := fun z => inverseBasis X L h z i 0
  let G := residual d b σ X
  let K := 1/4+σ^2+1/3+2^(9/2:ℝ)
  have hXp : 0<X := by linarith
  have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ hb).2 (by simpa using hbX))
  have hσ' : |σ|≤X-1 := by linarith
  have hF : ContDiffAt ℝ m F a := inverseBasis_entry_smoothAt X L h a ha i 0 m
  have hG : ContDiffAt ℝ m G a := (residual_smooth d b σ X hXp).contDiffAt.of_le (by exact_mod_cast (le_top : (m:ℕ∞)≤⊤))
  have hK : 0≤K := by dsimp [K]; positivity
  have hM : 0≤M b a X := by unfold M; positivity
  have Hprod := local_mul_deriv_bound F G a m hF hG
    (C*X*Real.sqrt X*(1+L)^6) (K*M b a X*X^(-5/2:ℝ))
    (by positivity) (by positivity)
    (fun l hl => by rw [Real.norm_eq_abs]; exact H X (by linarith) L hL a ha l (hl.trans hm) i 0)
    (fun l hl => by rw [Real.norm_eq_abs]; exact residual_bound d b a σ X hb hX hσ' l (hl.trans hm))
  have halfsq : σ^2≤X^2/4 := by
    have H := pow_le_pow_left₀ (abs_nonneg σ) hσ 2
    rw [sq_abs] at H
    nlinarith
  have hd : X^2/2≤(X+1/2)^2-σ^2 := by nlinarith
  have hdp : 0<(X+1/2)^2-σ^2 := (by positivity : 0<X^2/2).trans_le hd
  have hdinv : 1/((X+1/2)^2-σ^2)≤2/X^2 := by
    apply (div_le_div_iff₀ hdp (by positivity : 0<X^2)).2
    linarith
  have hpow : (2:ℝ)^m≤32 := (pow_le_pow_right₀ (by norm_num) hm).trans_eq (by norm_num)
  have Hx : X*Real.sqrt X*X^(-5/2:ℝ)=1/X := by
    rw [Real.sqrt_eq_rpow]
    calc
      _ = X^(1:ℝ)*X^(1/2:ℝ)*X^(-5/2:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hXp,← Real.rpow_add hXp]; norm_num; rw [Real.rpow_neg_one]
  unfold transferEntry
  change |iteratedDeriv m (fun z => (1/((X+1/2)^2-σ^2))*(F z*G z)) a|≤_
  rw [iteratedDeriv_const_mul (hF.mul hG),abs_mul,abs_of_pos (by positivity : 0<1/((X+1/2)^2-σ^2))]
  rw [Real.norm_eq_abs] at Hprod
  calc
    _ ≤ (2/X^2)*(32*(C*X*Real.sqrt X*(1+L)^6)*(K*M b a X*X^(-5/2:ℝ))) := by
      gcongr
      exact Hprod.trans (by gcongr)
    _ = (64*C)*K*M b a X*(1+L)^6/X^3 := by
      calc
        _ = (64*C)*K*M b a X*(1+L)^6*(X*Real.sqrt X*X^(-5/2:ℝ))/X^2 := by ring
        _ = _ := by rw [Hx]; ring

#print axioms transferEntry_bound_raw
end HilbertTransferDefectBound
