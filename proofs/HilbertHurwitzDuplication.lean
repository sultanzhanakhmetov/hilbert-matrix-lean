import HilbertWeightedMellinSeries
import HilbertZetaPoleCleared
open Complex Set Filter
open scoped Topology
namespace HilbertHurwitzDuplication
open HilbertWeightedMellinSeries HilbertZetaPoleCleared
set_option maxHeartbeats 1500000

noncomputable def rS (q s:ℝ):ℝ:=∑' n:ℕ,(q+n)^(-s)

theorem rS_eq (q s:ℝ) (hq:0<q) (hq1:q≤1) (hs:1<s):
    (rS q s:ℂ)=HZ (q:UnitAddCircle) (s:ℂ):=by
  have H:=HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re (show q∈Icc (0:ℝ) 1 from ⟨hq.le,hq1⟩) (s:=(s:ℂ)) (by simpa)
  have HC:=Complex.ofRealCLM.hasSum (power_summable q s hq hs).hasSum
  apply HasSum.unique HC
  apply H.congr_fun
  intro n
  have hq':0<q+(n:ℝ):=by positivity
  simp only [Complex.ofRealCLM_apply]
  rw [Real.rpow_neg hq'.le,Complex.ofReal_inv,Complex.ofReal_cpow hq'.le,one_div]
  congr 2 <;> push_cast <;> ring

theorem rS_dup (q s:ℝ) (hq:0<q) (hs:1<s):
    rS (q/2) s+rS ((q+1)/2) s=(2:ℝ)^s*rS q s:=by
  have he (n:ℕ):(q+((2*n:ℕ):ℝ))^(-s)=(2:ℝ)^(-s)*(q/2+n)^(-s):=by
    push_cast
    rw [show q+2*(n:ℝ)=2*(q/2+n) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  have ho (n:ℕ):(q+((2*n+1:ℕ):ℝ))^(-s)=(2:ℝ)^(-s)*((q+1)/2+n)^(-s):=by
    push_cast
    rw [show q+(2*(n:ℝ)+1)=2*((q+1)/2+n) by ring,Real.mul_rpow (by norm_num) (by positivity)]
  have H1:Summable (fun n:ℕ=>(q+((2*n:ℕ):ℝ))^(-s)):=by simp_rw [he];exact (power_summable (q/2) s (by positivity) hs).mul_left _
  have H2:Summable (fun n:ℕ=>(q+((2*n+1:ℕ):ℝ))^(-s)):=by simp_rw [ho];exact (power_summable ((q+1)/2) s (by positivity) hs).mul_left _
  have H:=tsum_even_add_odd (f:=fun n:ℕ=>(q+n)^(-s)) H1 H2
  simp_rw [he,ho,tsum_mul_left] at H
  unfold rS
  have E:(2:ℝ)^s*(2:ℝ)^(-s)=1:=by rw [← Real.rpow_add (by norm_num:0<(2:ℝ)),add_neg_cancel,Real.rpow_zero]
  calc
    _ = ((2:ℝ)^s*(2:ℝ)^(-s))*((∑' n:ℕ,(q/2+n)^(-s))+(∑' n:ℕ,((q+1)/2+n)^(-s))):=by rw [E,one_mul]
    _ = _:=by rw [mul_assoc,mul_add,H]

theorem cleared_dup_real (q s:ℝ) (hq:0<q) (hq1:q≤1) (hs:1<s):
    cleared ((q/2:ℝ):UnitAddCircle) (s:ℂ)+cleared (((q+1)/2:ℝ):UnitAddCircle) (s:ℂ)=
      (2:ℂ)^(s:ℂ)*cleared (q:UnitAddCircle) (s:ℂ):=by
  have Hne:(s:ℂ)≠1:=by exact_mod_cast (show s≠1 by linarith)
  rw [cleared_eq _ Hne,cleared_eq _ Hne,cleared_eq _ Hne,
    ← rS_eq (q/2) s (by positivity) (by linarith) hs,← rS_eq ((q+1)/2) s (by positivity) (by linarith) hs,
    ← rS_eq q s hq hq1 hs]
  have H := congrArg (fun x:ℝ=>(x:ℂ)) (rS_dup q s hq hs)
  push_cast at H
  rw [Complex.ofReal_cpow (by norm_num:0≤(2:ℝ))] at H
  linear_combination ((s:ℂ)-1)*H

theorem cleared_dup (q:ℝ) (hq:0<q) (hq1:q≤1) (z:ℂ):
    cleared ((q/2:ℝ):UnitAddCircle) z+cleared (((q+1)/2:ℝ):UnitAddCircle) z=
      (2:ℂ)^z*cleared (q:UnitAddCircle) z:=by
  have hL:Differentiable ℂ (fun z=>cleared ((q/2:ℝ):UnitAddCircle) z+cleared (((q+1)/2:ℝ):UnitAddCircle) z):=(cleared_diff _).add (cleared_diff _)
  have hR:Differentiable ℂ (fun z=>(2:ℂ)^z*cleared (q:UnitAddCircle) z):=(differentiable_const_cpow_of_neZero _).mul (cleared_diff _)
  have hE: ∃ᶠ z in 𝓝[≠] (2:ℂ),cleared ((q/2:ℝ):UnitAddCircle) z+cleared (((q+1)/2:ℝ):UnitAddCircle) z=(2:ℂ)^z*cleared (q:UnitAddCircle) z:=by
    rw [frequently_iff_seq_forall]
    let y:=fun n:ℕ=>(2:ℝ)+1/(n+2)
    have hy (n:ℕ):1<y n:=by
      dsimp [y]
      have H:0<(1:ℝ)/(n+2):=by positivity
      linarith only [H]
    refine ⟨fun n=>(y n:ℂ),?_,fun n=>cleared_dup_real q (y n) hq hq1 (hy n)⟩
    rw [tendsto_nhdsWithin_iff]
    constructor
    · rw [← ofReal_ofNat,tendsto_ofReal_iff]
      have H:=tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
      simpa [y,one_div] using H.const_add (2:ℝ)
    · exact Eventually.of_forall (fun n=>by
        simp only [mem_compl_iff,mem_singleton_iff,y]
        intro h
        have H:=congrArg Complex.re h
        change 2+1/((n:ℝ)+2)=2 at H
        have H':0<(1:ℝ)/(n+2):=by positivity
        linarith only [H,H'])
  have hLA:AnalyticOnNhd ℂ _ (univ:Set ℂ):=fun w _=>hL.analyticAt w
  have hRA:AnalyticOnNhd ℂ _ (univ:Set ℂ):=fun w _=>hR.analyticAt w
  exact hLA.eqOn_of_preconnected_of_frequently_eq hRA isPreconnected_univ (mem_univ _) hE (mem_univ _)

theorem HZ_dup (q:ℝ) (hq:0<q) (hq1:q≤1) (z:ℂ) (hz:z≠1):
    HZ ((q/2:ℝ):UnitAddCircle) z+HZ (((q+1)/2:ℝ):UnitAddCircle) z=
      (2:ℂ)^z*HZ (q:UnitAddCircle) z:=by
  have H:=cleared_dup q hq hq1 z
  simp_rw [cleared_eq _ hz] at H
  apply mul_left_cancel₀ (sub_ne_zero.mpr hz : z-1≠0)
  linear_combination H

#print axioms rS_eq
#print axioms rS_dup
#print axioms cleared_dup_real
#print axioms cleared_dup
#print axioms HZ_dup
end HilbertHurwitzDuplication
