import Hilbert18RankBracket
import Hilbert18XiGrowth
open Filter Set
open scoped Topology
namespace Hilbert18RankGrowth
open Hilbert18RankBracket Hilbert18RankPhaseApprox Hilbert18XiGrowth Hilbert18RankRounding Hilbert18Statement Hilbert18RankFrequency HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1200000

theorem rank_growth (α ε:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ hn:0<n,
      |(thresholdRank n hn α ε:ℝ)-g ε 0/Real.pi*Real.log (anchor α n)|≤C := by
  obtain ⟨D,hD,HD⟩:=rank_bracket α ε ha hε hε1
  obtain ⟨K,hK,HK⟩:=xi_growth α ε ha hε hε1
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  let J:=theta α (g ε 0)/Real.pi+1/2
  let C:=D+1+K+|J|
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [HD,HK,(anchor_tendsto α).eventually_ge_atTop 1,Hlog.eventually_ge_atTop 1] with n Hn Hg hN hL hn
  let N:=anchor α n
  let L:=Real.log N
  let X:=Xi α ε L
  let R:ℝ:=thresholdRank n hn α ε
  have hN21:1≤N^2:=by nlinarith [show 1≤N from hN]
  have hLp:0<L:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL
  obtain ⟨Hxl,Hlo,Hhi⟩:=Hn hn
  have H1:(⌊X-D/N^2⌋₊:ℝ)≤R:=Nat.cast_le.mpr Hlo
  have H2:R≤(⌊X+D/N^2⌋₊:ℝ):=Nat.cast_le.mpr Hhi
  have H3:X-D/N^2<(⌊X-D/N^2⌋₊:ℝ)+1:=Nat.lt_floor_add_one _
  have H4:(⌊X+D/N^2⌋₊:ℝ)≤X+D/N^2:=Nat.floor_le (by linarith [show 0≤D/N^2 by positivity])
  have Hδ:D/N^2≤D:=div_le_self hD.le hN21
  have HR:|R-X|≤D+1:=abs_le.mpr ⟨by linarith,by linarith⟩
  have Hg':|X-(g ε 0/Real.pi*L+J)|≤K/L:=by
    convert Hg using 2 <;> dsimp [J,L] <;> ring
  have Hsmall:K/L≤K:=div_le_self hK.le hL
  have EH:R-g ε 0/Real.pi*L=(R-X)+(X-(g ε 0/Real.pi*L+J))+J:=by ring
  change |R-g ε 0/Real.pi*L|≤C
  rw [EH]
  refine ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ?_
  dsimp [C]
  linarith

theorem failure_near (x E:ℝ) (r:ℕ) (hE:0≤E) (hx:0≤x-E)
    (hlo:⌊x-E⌋₊≤r) (hhi:r≤⌊x+E⌋₊) (hbad:r≠⌊x⌋₊):
    ∃ z:ℤ,|x-(z:ℝ)|≤E := by
  by_contra! H
  obtain ⟨Hl,Hh⟩:=stable_floor x E hE (by intro z;exact H z)
  have Hlo:⌊x-E⌋₊=⌊x⌋₊:=by
    rw [← Int.floor_toNat,← Int.floor_toNat,Hl]
  have Hhi:⌊x+E⌋₊=⌊x⌋₊:=by
    rw [← Int.floor_toNat,← Int.floor_toNat,Hh]
  rw [Hlo] at hlo
  rw [Hhi] at hhi
  exact hbad (le_antisymm hhi hlo)

#print axioms rank_growth
#print axioms failure_near
end Hilbert18RankGrowth
