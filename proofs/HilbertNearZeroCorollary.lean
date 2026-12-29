import HilbertNearZeroCount
open Finset Filter
namespace HilbertNearZeroCorollary
open HilbertNearZeroCount
set_option maxHeartbeats 1000000

theorem near_zero_count (α β B:ℝ) (hα:1/2≤α) (hβ:1<β) (hB:0≤B):
    ∃ C≥0,∀ T:ℕ,1≤T → ((nearSet α β B T).card:ℝ)≤C*Real.log (2*(T:ℝ)):=by
  classical
  obtain ⟨M,D,hD,HD⟩:=count_large α β B hα hβ hB
  have hlog:0<Real.log 2:=Real.log_pos (by norm_num)
  refine ⟨D+M/Real.log 2,by positivity,?_⟩
  intro T hT
  have hT':1≤(T:ℝ):=by exact_mod_cast hT
  have Hlog:Real.log 2≤Real.log (2*(T:ℝ)):=Real.log_le_log (by norm_num) (by linarith)
  have Hnon:0≤Real.log (2*(T:ℝ)):=hlog.le.trans Hlog
  have HM:(M:ℝ)≤(M:ℝ)/Real.log 2*Real.log (2*(T:ℝ)):=by
    have H:=mul_le_mul_of_nonneg_left Hlog (show 0≤(M:ℝ)/Real.log 2 by positivity)
    rwa [div_mul_cancel₀ _ hlog.ne'] at H
  by_cases h:M≤T
  · let S:=nearSet α β B T
    have Hsub:S⊆(range M)∪(S.filter (fun n=>M≤n)):=by
      intro n hn
      by_cases hM:M≤n
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,hM⟩)
      · exact mem_union_left _ (mem_range.mpr (by omega))
    have Hcard:S.card≤M+(S.filter (fun n=>M≤n)).card:=by
      exact (card_le_card Hsub).trans (by simpa using card_union_le (range M) (S.filter (fun n=>M≤n)))
    have Hcast:(S.card:ℝ)≤(M:ℝ)+((S.filter (fun n=>M≤n)).card:ℝ):=by exact_mod_cast Hcard
    exact (Hcast.trans (add_le_add HM (HD T h))).trans_eq (by ring)
  · have Hsub:nearSet α β B T ⊆ range M:=by
      intro n hn
      simp only [nearSet,mem_filter,mem_Icc] at hn
      exact mem_range.mpr (by omega)
    have Hcast:((nearSet α β B T).card:ℝ)≤M:=by
      exact_mod_cast (card_le_card Hsub).trans_eq (card_range _)
    exact (Hcast.trans HM).trans (by nlinarith [mul_nonneg hD Hnon])
#print axioms near_zero_count
end HilbertNearZeroCorollary
