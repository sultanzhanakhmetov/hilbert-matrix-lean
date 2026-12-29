import Hilbert18TransitionRatio
import Hilbert18RootCountProduct
open Set Filter
open scoped Topology
namespace Hilbert18TransitionEffective
open Hilbert18TransitionRatio Hilbert18TransitionUnscaled Hilbert18CriticalData Hilbert18AmplitudeContinuous HilbertStatement HilbertTailFinal HilbertBelowMain HilbertPivotLogBounds
set_option maxHeartbeats 1000000

theorem Uzero (α:ℝ)(n:ℕ):U α n 0=(anchor α n)^(3/8:ℝ)*detHilbert n α 1:=by
  unfold U exponent
  simp

theorem Uzero_pos (α:ℝ)(hα:1/2≤α)(n:ℕ)(hN:0<anchor α n):
    0<U α n 0:=by
  rw [Uzero]
  exact mul_pos (Real.rpow_pos_of_pos hN _) (Hilbert18RootCountProduct.det_one_pos α n hα)

theorem ratio_eq (α:ℝ)(n:ℕ)(a:ℝ)(hN:0<anchor α n):
    U α n a/U α n 0=Real.exp (-(a^2*Real.log (anchor α n)/2))*
       (detHilbert n α (Real.cosh (Real.pi*a))/detHilbert n α 1):=by
  rw [Uzero]
  unfold U exponent
  rw [show -(a^2/2-3/8)=-(a^2/2)+3/8 by ring,Real.rpow_add hN,Real.rpow_def_of_pos hN]
  by_cases h:detHilbert n α 1=0
  · simp [h]
  · field_simp [h,(Real.rpow_pos_of_pos hN (3/8:ℝ)).ne']

theorem effective_bound (α X:ℝ)(hα:1/2≤α)(hX:0≤X):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ x∈Icc 0 X,
    let N:=anchor α n
    let L:=Real.log N
    let a:=x/(L+ell α)
    |Real.exp (-(a^2*L/2))*(detHilbert n α (Real.cosh (Real.pi*a))/detHilbert n α 1)-f α x|≤C/L^2:=by
  obtain ⟨C,hC,D,hD,HD⟩:=unscaled_error α hα
  obtain ⟨J,hJ,HJ⟩:=critical_relative α hα
  have hH:0<2*K α:=by unfold K;have H:=regularAmplitude_pos α 0 hα;positivity
  let B:=2*(4*C*(X^2+X)/(2*K α)+4*D/(2*K α)+J+1)
  refine ⟨B,by dsimp [B];positivity,?_⟩
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [HD,HJ,Hlog.eventually_ge_atTop (2+2*|ell α|+2*X),(anchor_tendsto α).eventually_ge_atTop (max 1 (Real.sqrt (2*J)))] with n Hn Hcrit hL hN x hx
  let N:=anchor α n
  let L:=Real.log N
  let La:=L+ell α
  let a:=x/La
  have hN1:1≤N:=(le_max_left _ _).trans hN
  have hNp:0<N:=by linarith
  have hLbig:2+2*|ell α|+2*X≤L:=hL
  have hLp:0<L:=by linarith [abs_nonneg (ell α)]
  have hLa:0<La:=by dsimp [La];linarith [neg_abs_le (ell α),abs_nonneg (ell α)]
  have hLa2:L/2≤La:=by dsimp [La];linarith [neg_abs_le (ell α),abs_nonneg (ell α)]
  have hXa:X≤La:= (show X≤L/2 by linarith [abs_nonneg (ell α)]).trans hLa2
  have hL2:0<L^2:=sq_pos_of_pos hLp
  have HLog: L≤N:=by
    have H:=Real.log_le_sub_one_of_pos hNp
    dsimp [L];linarith
  have HNinv:1/N^2≤1/L^2:=one_div_le_one_div_of_le hL2 (pow_le_pow_left₀ hLp.le HLog 2)
  have hδ:0≤J/N^2:=by positivity
  have hδ1:J/N^2≤1/2:=by
    apply (div_le_iff₀ (sq_pos_of_pos hNp)).mpr
    have HH:=pow_le_pow_left₀ (Real.sqrt_nonneg (2*J)) ((le_max_right _ _).trans hN) 2
    rw [Real.sq_sqrt (by positivity)] at HH
    linarith
  have ha0:0≤a:=div_nonneg hx.1 hLa.le
  have ha1:a≤1:=(div_le_one hLa).mpr (hx.2.trans hXa)
  change |Real.exp (-(a^2*L/2))*(detHilbert n α (Real.cosh (Real.pi*a))/detHilbert n α 1)-f α x|≤B/L^2
  rw [← ratio_eq α n a hNp]
  by_cases hx0:x=0
  · have H0:a=0:=by simp [a,hx0]
    rw [H0,hx0,div_self (Uzero_pos α hα n hNp).ne']
    have Hf:f α 0=1:=by unfold f;split_ifs <;> simp
    rw [Hf,sub_self,abs_zero]
    positivity
  · have hxp:0<x:=lt_of_le_of_ne hx.1 (Ne.symm hx0)
    have hap:0<a:=div_pos hxp hLa
    have Herror:=Hn a ⟨hap,ha1⟩
    change |U α n a-target α L a|≤_ at Herror
    let T:=2*K α*La^(p α)
    have hT:0<T:=mul_pos hH (Real.rpow_pos_of_pos hLa _)
    have Hct:|U α n 0/T-1|≤J/N^2:=by rw [Uzero];exact Hcrit
    have Htarget:target α L a=T*f α x:=by
      rw [target_factor α L a hLa]
      have E:a*(L+ell α)=x:=by
        change x/La*La=x
        exact div_mul_cancel₀ _ hLa.ne'
      rw [E]
    rw [Htarget] at Herror
    have H:=ratio_error _ _ _ _ _ _ hT hδ hδ1 Hct Herror (f_bound α x)
    refine H.trans ?_
    have Hax:a*L≤2*X:=by
      dsimp [a]
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ hLa).mpr
      nlinarith [mul_le_mul_of_nonneg_right hx.2 hLp.le,mul_le_mul_of_nonneg_left hLa2 hX]
    have HN2:L^2/N^2≤1:=(div_le_one (sq_pos_of_pos hNp)).mpr (pow_le_pow_left₀ hLp.le HLog 2)
    have HNδ:J/N^2≤J/L^2:=by
      exact div_le_div_of_nonneg_left hJ.le hL2 (pow_le_pow_left₀ hLp.le HLog 2)
    by_cases h:α=1/2
    · rw [if_pos h]
      have HT:T=2*K α:=by unfold T p;rw [if_pos h,Real.rpow_zero,mul_one]
      rw [HT]
      have Ha2:a^2≤4*X^2/L^2:=by
        apply (le_div_iff₀ hL2).mpr
        have XX:=pow_le_pow_left₀ (mul_nonneg ha0 hLp.le) Hax 2
        nlinarith only [XX]
      have HDN:D/N^2≤D/L^2:=div_le_div_of_nonneg_left hD.le hL2 (pow_le_pow_left₀ hLp.le HLog 2)
      have HCa:C*a^2≤4*C*X^2/L^2:=by
        exact (mul_le_mul_of_nonneg_left Ha2 hC.le).trans_eq (by ring)
      have HS:(C*a^2+D/N^2)/(2*K α)≤(4*C*X^2/L^2+D/L^2)/(2*K α):=div_le_div_of_nonneg_right (add_le_add HCa HDN) hH.le
      refine (mul_le_mul_of_nonneg_left (add_le_add HS HNδ) (by norm_num:0≤(2:ℝ))).trans ?_
      have E:2*((4*C*X^2/L^2+D/L^2)/(2*K α)+J/L^2)=2*((4*C*X^2+D)/(2*K α)+J)/L^2:=by ring
      rw [E]
      apply div_le_div_of_nonneg_right _ hL2.le
      dsimp [B]
      have Hp:0≤(4*C*X+3*D)/(2*K α):=by positivity
      linarith only [Hp,show 2*((4*C*X^2+D)/(2*K α)+J)+2*((4*C*X+3*D)/(2*K α)+1)=2*(4*C*(X^2+X)/(2*K α)+4*D/(2*K α)+J+1) by ring]
    · rw [if_neg h]
      have HT:T=2*K α*La:=by unfold T p;rw [if_neg h,Real.rpow_one]
      rw [HT]
      have HLaSq:0<La^2:=sq_pos_of_pos hLa
      have HLaL:L^2/4≤La^2:=by nlinarith [pow_le_pow_left₀ (by positivity:0≤L/2) hLa2 2]
      have HA:a/La≤4*X/L^2:=by
        have E:a/La=x/La^2:=by dsimp [a];ring
        rw [E]
        have H0:x/La^2≤X/La^2:=div_le_div_of_nonneg_right hx.2 HLaSq.le
        refine H0.trans ?_
        calc
          _ ≤ X/(L^2/4):=div_le_div_of_nonneg_left hX (by positivity) HLaL
          _ = _:=by ring
      have Hratio:(1+L)/La≤4:=(div_le_iff₀ hLa).mpr (by linarith [hLa2,hLbig,abs_nonneg (ell α)])
      have HDN:D*(1+L)/N^2/La≤4*D/L^2:=by
        have E:D*(1+L)/N^2/La=D/N^2*((1+L)/La):=by ring
        rw [E]
        exact (mul_le_mul (div_le_div_of_nonneg_left hD.le hL2 (pow_le_pow_left₀ hLp.le HLog 2)) Hratio (by positivity) (by positivity)).trans_eq (by ring)
      have HS:(C*a+D*(1+L)/N^2)/(2*K α*La)≤(4*C*X/L^2+4*D/L^2)/(2*K α):=by
        rw [show (C*a+D*(1+L)/N^2)/(2*K α*La)=(C*(a/La)+D*(1+L)/N^2/La)/(2*K α) by ring]
        apply div_le_div_of_nonneg_right _ hH.le
        exact add_le_add ((mul_le_mul_of_nonneg_left HA hC.le).trans_eq (by ring)) HDN
      refine (mul_le_mul_of_nonneg_left (add_le_add HS HNδ) (by norm_num:0≤(2:ℝ))).trans ?_
      rw [show 2*((4*C*X/L^2+4*D/L^2)/(2*K α)+J/L^2)=2*((4*C*X+4*D)/(2*K α)+J)/L^2 by ring]
      apply div_le_div_of_nonneg_right _ hL2.le
      dsimp [B]
      have Hp:0≤4*C*X^2/(2*K α):=by positivity
      linarith only [Hp,show 2*((4*C*X+4*D)/(2*K α)+J)+2*(4*C*X^2/(2*K α)+1)=2*(4*C*(X^2+X)/(2*K α)+4*D/(2*K α)+J+1) by ring]

#print axioms Uzero
#print axioms Uzero_pos
#print axioms ratio_eq
#print axioms effective_bound
end Hilbert18TransitionEffective
