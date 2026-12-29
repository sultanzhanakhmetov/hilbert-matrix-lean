import Hilbert18ArticleBarnes
import Hilbert18CriticalData
open Filter Set Complex
open scoped Topology
namespace Hilbert18FullUniform
open Hilbert18ArticleBarnes Hilbert18BarnesImaginary Hilbert18UniformWave HilbertStatement HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1400000

noncomputable def endpoint (α L:ℝ):ℝ:=
  2*Hilbert18CriticalData.K α*(L+Hilbert18CriticalData.ell α)^(Hilbert18CriticalData.p α)
noncomputable def barnesLeading (α a L:ℝ):ℝ:=
  if a=0 then endpoint α L else (2*Cbarnes α ((a:ℂ)*I)*Complex.exp (((a*L:ℝ):ℂ)*I)).re

theorem uniform_barnes_all (α A:ℝ)(hα:1/2≤α)(hA:0<A):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 A,
      let N:=anchor α n
      |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-barnesLeading α a (Real.log N)|
      ≤C*waveScale α a (Real.log N)/N^2:=by
  obtain ⟨C1,hC1,H1⟩:=uniform_barnes_positive α A hα hA
  obtain ⟨C2,hC2,H2⟩:=Hilbert18CriticalData.critical_relative α hα
  let K:=Hilbert18CriticalData.K α
  let ell:=Hilbert18CriticalData.ell α
  have hK:0<K:=K_positive α hα
  let C:=C1+C2*(2*K*(1+|ell|))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [H1,H2,HL.eventually_ge_atTop (1+|ell|),(anchor_tendsto α).eventually_ge_atTop 1] with n hn1 hn2 hL hN a ha
  let N:=anchor α n
  let L:=Real.log N
  have hNp:0<N:=by dsimp [N];linarith
  have hL0:0≤L:=by change 1+|ell|≤L at hL;linarith [abs_nonneg ell]
  have hS:0≤waveScale α a L:=by
    unfold waveScale
    by_cases hh:α=1/2
    · simp [hh]
    · by_cases hz:a=0
      · rw [if_neg hh,if_pos hz];linarith
      · rw [if_neg hh,if_neg hz]
        exact add_nonneg zero_le_one (le_min hL0 (div_nonneg zero_le_one ha.1))
  by_cases h:a=0
  · subst a
    have hLpos:0<L+ell:=by change 1+|ell|≤L at hL;linarith [neg_abs_le ell]
    have hd:0<endpoint α L:=by unfold endpoint;change 0<2*K*(L+ell)^(Hilbert18CriticalData.p α);positivity
    have Hb: endpoint α L≤2*K*(1+|ell|)*waveScale α 0 L:=by
      unfold endpoint Hilbert18CriticalData.p waveScale
      change 2*K*(L+ell)^(if α=1/2 then 0 else 1)≤_
      by_cases hh:α=1/2
      · rw [if_pos hh,if_pos hh,Real.rpow_zero]
        nlinarith [mul_nonneg hK.le (abs_nonneg ell)]
      · rw [if_neg hh,if_neg hh,if_pos rfl,Real.rpow_one]
        have He:ell≤|ell|:=le_abs_self _
        have HH: L+ell≤(1+|ell|)*(1+L):=by nlinarith [mul_nonneg (abs_nonneg ell) hL0]
        exact (mul_le_mul_of_nonneg_left HH (by positivity : 0≤2*K)).trans_eq (by ring)
    change |N^(3/8:ℝ)*detHilbert n α 1/endpoint α L-1|≤C2/N^2 at hn2
    rw [div_sub_one hd.ne',abs_div,abs_of_pos hd] at hn2
    have H:|N^(3/8:ℝ)*detHilbert n α 1-endpoint α L|≤C2/N^2*endpoint α L:=(div_le_iff₀ hd).mp hn2
    change |N^(-exponent 0)*detHilbert n α (Real.cosh (Real.pi*0))-barnesLeading α 0 L|≤C*waveScale α 0 L/N^2
    rw [barnesLeading,if_pos rfl,mul_zero,Real.cosh_zero,show -exponent 0=3/8 by norm_num [exponent]]
    refine (H.trans (mul_le_mul_of_nonneg_left Hb (by positivity))).trans ?_
    dsimp [C]
    have Hc:0≤C1*waveScale α 0 L/N^2:=by positivity
    calc
      _ = (C2*(2*K*(1+|ell|)))*waveScale α 0 L/N^2:=by ring
      _ ≤ C1*waveScale α 0 L/N^2 + (C2*(2*K*(1+|ell|)))*waveScale α 0 L/N^2:=le_add_of_nonneg_left Hc
      _ = _:=by ring
  · have H:=hn1 a ⟨lt_of_le_of_ne ha.1 (Ne.symm h),ha.2⟩
    change |N^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))-barnesLeading α a L|≤C*waveScale α a L/N^2
    rw [barnesLeading,if_neg h]
    refine H.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hS) (sq_nonneg N))
    dsimp [C]
    linarith [show 0≤C2*(2*K*(1+|ell|)) by positivity]

#print axioms uniform_barnes_all
end Hilbert18FullUniform
