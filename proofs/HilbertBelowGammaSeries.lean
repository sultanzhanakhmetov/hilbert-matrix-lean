import HilbertBelowGammaDominated
import ReferenceUnsmoothing
open Set Filter MeasureTheory Finset
open scoped Topology
namespace HilbertBelowGammaSeries
open HilbertBelowLogGammaKernel HilbertBelowGammaDominated TraceGammaIntegral
set_option maxHeartbeats 1500000

noncomputable def term (q:ℝ) (n:ℕ):ℝ:=Real.log ((q+n)/(1+n))-(q-1)/(1+n)

theorem term_limit (q:ℝ) (hq:0<q):
    Tendsto (fun N:ℕ=>∑ n∈range (N+1),term q n) atTop (𝓝 (-Real.log (Real.Gamma q)-(q-1)*Real.eulerMascheroniConstant)):=by
  have Hq: Tendsto (fun N:ℕ=>Real.log (Real.GammaSeq q N)) atTop (𝓝 (Real.log (Real.Gamma q))) :=
    (Real.continuousAt_log (Real.Gamma_pos_of_pos hq).ne').tendsto.comp (Real.GammaSeq_tendsto_Gamma q)
  have H1: Tendsto (fun N:ℕ=>Real.log (Real.GammaSeq 1 N)) atTop (𝓝 0) := by
    simpa [Real.Gamma_one] using (Real.continuousAt_log (show Real.Gamma 1≠0 by simp [Real.Gamma_one])).tendsto.comp (Real.GammaSeq_tendsto_Gamma 1)
  have Hh:Tendsto (fun N:ℕ=>(harmonic (N+1):ℝ)-Real.log N) atTop (𝓝 Real.eulerMascheroniConstant):=by
    have H:= Real.tendsto_harmonic_sub_log.add tendsto_one_div_add_atTop_nhds_zero_nat
    simp only [add_zero] at H
    apply H.congr
    intro N
    rw [harmonic_succ]
    push_cast
    ring
  have H:=(H1.sub Hq).sub (Hh.const_mul (q-1))
  simp only [zero_sub] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [log_GammaSeq 1 (by norm_num) N hN,log_GammaSeq q hq N hN]
  unfold term
  have HL (n:ℕ):Real.log ((q+n)/(1+n))=Real.log (q+n)-Real.log (1+n):=Real.log_div (by positivity) (by positivity)
  simp_rw [HL]
  -- expand finite harmonic sum
  have E:(∑ n∈range (N+1),(q-1)/(1+(n:ℝ)))=(q-1)*(harmonic (N+1):ℝ):=by
    have HH:=ReferenceUnsmoothing.harmonic_sum_range (N+1)
    rw [Finset.sum_range_succ'] at HH
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,div_zero,add_zero] at HH
    rw [← HH,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    ring
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,E]
  ring

#print axioms term_limit
end HilbertBelowGammaSeries
