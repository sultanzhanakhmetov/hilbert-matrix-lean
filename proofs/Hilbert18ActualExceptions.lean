import Hilbert18RankGrowth
import Hilbert18ExceptionSeparation
open Filter Set Finset
open scoped Topology
namespace Hilbert18ActualExceptions
open Hilbert18RankGrowth Hilbert18RankBracket Hilbert18RankPhaseApprox Hilbert18XiGrowth Hilbert18ExceptionSeparation Hilbert18ExceptionAsymptotic Hilbert18RankFrequency Hilbert18Statement HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1700000

def bad (α ε:ℝ) (n:ℕ):Prop:=∃ hn:0<n,thresholdRank n hn α ε≠⌊Xi α ε (Real.log (anchor α n))⌋₊

noncomputable def failures (α ε:ℝ) (X:ℕ):Finset ℕ:=by
  classical
  exact (range (X+1)).filter (bad α ε)

/-- Corollary 7.2 with an explicit linear envelope in log(2X). -/
theorem actual_exception_log_bound (α ε:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1):
    ∃ C≥0,∀ X:ℕ,1≤X→((failures α ε X).card:ℝ)≤g ε 0/Real.pi*Real.log (2*(X:ℝ))+C := by
  classical
  obtain ⟨D,hD,HD⟩:=rank_bracket α ε ha hε hε1
  obtain ⟨K,hK,HK⟩:=xi_growth α ε ha hε hε1
  obtain ⟨nsep,Hsep⟩:=xi_separation α ε D ha hε hε1 hD
  let G:=fun n:ℕ=>Xi α ε (Real.log (anchor α n))
  let E:=fun n:ℕ=>D/(anchor α n)^2
  let a:=g ε 0/Real.pi
  let J:=theta α (g ε 0)/Real.pi+1/2
  let B:=|J|+K+D
  have ha0:0<a:=div_pos (Hilbert18RelativeThreshold.g_pos ε 0 hε hε1) Real.pi_pos
  have hB:0≤B:=by dsimp [B];positivity
  have Hanchor:∀ᶠ n:ℕ in atTop,anchor α n≤2*(n:ℝ):=by
    have H:=tendsto_natCast_atTop_atTop (R:=ℝ)
    filter_upwards [H.eventually_ge_atTop ((α-1)/2)] with n hn
    unfold anchor HilbertActualWaveError.X
    linarith
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  obtain ⟨m,Hm⟩:=eventually_atTop.mp (HD.and (HK.and ((Hanchor.and ((anchor_tendsto α).eventually_ge_atTop 1)).and (HL.eventually_ge_atTop 1))))
  let n0:=max (max m nsep) 1
  let C:=B+1+(n0:ℝ)
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro X hX
  let S:Finset ℕ:=(failures α ε X).filter (fun n=>n0≤n)
  have hXr:1≤(X:ℝ):=by exact_mod_cast hX
  have HS(n:ℕ)(hn:n∈S):n≤X ∧ bad α ε n ∧ n0≤n := by
    have H:=mem_filter.mp hn
    have H':=mem_filter.mp (show n∈(range (X+1)).filter (bad α ε) from H.1)
    exact ⟨by have Hh:=mem_range.mp H'.1;omega,H'.2,H.2⟩
  have Hnear(n:ℕ)(hn:n∈S):∃ z:ℤ,|G n-(z:ℝ)|≤E n:=by
    have HH:=HS n hn
    obtain ⟨hnpos,Hbad⟩:=HH.2.1
    have hm:m≤n:=((le_max_left _ _).trans (le_max_left _ _)).trans HH.2.2
    obtain ⟨Hxl,Hlo,Hhi⟩:=(Hm n hm).1 hnpos
    exact failure_near _ _ _ (by dsimp [E];positivity) Hxl Hlo Hhi Hbad
  let z:=fun n:ℕ=>if h:n∈S then Classical.choose (Hnear n h) else (0:ℤ)
  have Hz(n:ℕ)(hn:n∈S):|G n-(z n:ℝ)|≤E n:=by
    dsimp [z]
    rw [dif_pos hn]
    exact Classical.choose_spec (Hnear n hn)
  have Hrange(n:ℕ)(hn:n∈S):0≤G n-E n ∧ G n+E n≤a*Real.log (2*(X:ℝ))+B := by
    have HH:=HS n hn
    have hm:m≤n:=((le_max_left _ _).trans (le_max_left _ _)).trans HH.2.2
    have hnp:0<n:=lt_of_lt_of_le (by norm_num : 0<1) ((le_max_right _ _).trans HH.2.2)
    obtain ⟨Hxl,_,_⟩:=(Hm n hm).1 hnp
    refine ⟨Hxl,?_⟩
    have Hgrow:|G n-(a*Real.log (anchor α n)+J)|≤K/Real.log (anchor α n):=by
      convert (Hm n hm).2.1 using 2 <;> dsimp [G,a,J] <;> ring
    have hN:1≤anchor α n:=(Hm n hm).2.2.1.2
    have hL:1≤Real.log (anchor α n):=(Hm n hm).2.2.2
    have hNup:anchor α n≤2*(X:ℝ):=((Hm n hm).2.2.1.1).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast HH.1) (by norm_num))
    have Hlogup:=Real.log_le_log (by linarith :0<anchor α n) hNup
    have Hgrow':G n≤a*Real.log (anchor α n)+J+K:=by
      have H:=div_le_self hK.le hL
      linarith [(abs_le.mp Hgrow).2,H]
    have HE:E n≤D:=div_le_self hD.le (by nlinarith)
    have Ha:=mul_le_mul_of_nonneg_left Hlogup ha0.le
    dsimp [B]
    linarith [le_abs_self J]
  have Hseparate:∀ n∈S,∀ k∈S,n<k→E n+E k<G k-G n := by
    intro n hn k hk hnk
    have hn0: nsep≤n:=((le_max_right _ _).trans (le_max_left _ _)).trans (HS n hn).2.2
    exact Hsep n hn0 k hnk
  have Hcount:=log_count_bound S G E z (X:ℝ) a B 0 hXr ha0.le (add_nonneg (mul_nonneg ha0.le (Real.log_nonneg (by linarith))) hB) Hz Hrange Hseparate
  have Hsub:failures α ε X⊆S∪range n0:=by
    intro n hn
    by_cases h:n0≤n
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,h⟩)
    · exact mem_union_right _ (mem_range.mpr (lt_of_not_ge h))
  have Hcard: (failures α ε X).card≤S.card+n0:=(card_le_card Hsub).trans (by simpa [card_range] using card_union_le S (range n0))
  have Hcardr:((failures α ε X).card:ℝ)≤(S.card:ℝ)+n0:=by exact_mod_cast Hcard
  dsimp [a,C] at *
  linarith

#print axioms actual_exception_log_bound
end Hilbert18ActualExceptions
