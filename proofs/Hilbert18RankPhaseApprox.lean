import Hilbert18FirstProxy
import Hilbert18ThresholdLipschitz
import Hilbert18GridIndex
open Filter Set
open scoped Topology
namespace Hilbert18RankPhaseApprox
open Hilbert18FirstProxy Hilbert18ThresholdLipschitz Hilbert18GridIndex Hilbert18GridCount Hilbert18RankFrequency Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18RankFrequency Hilbert18Statement Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18RelativeRankFinal Hilbert18RelativeThreshold Hilbert18ProbeControl HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

noncomputable def Xi (α ε L:ℝ):ℝ:=phaseL α L (g ε (proxy α L))/Real.pi+1/2

theorem threshold_approx (α ε:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1):
    ∃ K>0,∀ᶠ n:ℕ in atTop,∀ hn:0<n,
       let L:=Real.log (anchor α n)
       let t:=g ε (freqAt α n (firstIndex n hn))
       let q:=g ε (proxy α L)
       let a0:=g ε 0
       t∈Icc a0 (g ε 1) ∧ q∈Icc a0 (g ε 1) ∧
       |t-a0|≤K/L^2 ∧ |q-a0|≤K/L^2 ∧ |t-q|≤K/((anchor α n)^2*L^2) := by
  obtain ⟨C,hC,K,hK,H⟩:=proxy_eventual α ha
  obtain ⟨D,hD,HD⟩:=g_quadratic_lipschitz ε hε hε1
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  let K0:=D*C^2+D*C*K
  refine ⟨K0,by dsimp [K0];positivity,?_⟩
  filter_upwards [H,HL.eventually_ge_atTop 1,(anchor_tendsto α).eventually_ge_atTop 1] with n Hn hL hN hn
  let L:=Real.log (anchor α n)
  let p:=proxy α L
  let a:=freqAt α n (firstIndex n hn)
  have hLp:0<L:=lt_of_lt_of_le (by norm_num : (0:ℝ)<1) hL
  have hNp:0<anchor α n:=by linarith
  obtain ⟨hp,ha0,_,Hp,Ha,HE⟩:=Hn hn
  have Ht0:=HD 0 a le_rfl ha0.1 ha0.2
  have Hq0:=HD 0 p le_rfl hp.1.le hp.2.le
  have HH(x:ℝ)(hx:0≤x)(h1:x≤1)(h2:x≤C/L):|g ε x-g ε 0|≤K0/L^2:=by
    have HH:=HD 0 x le_rfl hx h1
    rw [abs_of_nonneg HH.1]
    calc
      _ ≤ D*x*(x-0):=HH.2
      _ ≤ D*(C/L)*(C/L):=by rw [sub_zero];gcongr
      _ = D*C^2/L^2:=by ring
      _ ≤ _:=div_le_div_of_nonneg_right (by dsimp [K0];nlinarith [show 0≤D*C*K by positivity]) (sq_nonneg _)
  refine ⟨⟨g_monotone_nonneg ε 0 a hε hε1 le_rfl ha0.1,g_monotone_nonneg ε a 1 hε hε1 ha0.1 ha0.2⟩,
    ⟨g_monotone_nonneg ε 0 p hε hε1 le_rfl hp.1.le,g_monotone_nonneg ε p 1 hε hε1 hp.1.le hp.2.le⟩,HH a ha0.1 ha0.2 Ha,HH p hp.1.le hp.2.le Hp,?_⟩
  have Hdiff(x y:ℝ)(hx:0≤x)(hxy:x≤y)(hy:y≤1)(hb:y≤C/L)
      (he:|y-x|≤K/((anchor α n)^2*L)) : |g ε y-g ε x|≤K0/((anchor α n)^2*L^2):=by
    have H:=HD x y hx hxy hy
    rw [abs_of_nonneg H.1]
    rw [abs_of_nonneg (sub_nonneg.mpr hxy)] at he
    calc
      _ ≤ D*y*(y-x):=H.2
      _ ≤ D*(C/L)*(K/((anchor α n)^2*L)):=by gcongr <;> linarith [hxy]
      _ = D*C*K/((anchor α n)^2*L^2):=by field_simp [hLp.ne',hNp.ne'] <;> ring
      _ ≤ _:=div_le_div_of_nonneg_right (by dsimp [K0];nlinarith [show 0≤D*C^2 by positivity]) (by positivity)
  change |g ε a-g ε p|≤_
  change |a-p|≤K/((anchor α n)^2*L) at HE
  rcases le_total p a with h|h
  · exact Hdiff p a hp.1.le h ha0.2 Ha HE
  · rw [abs_sub_comm]
    exact Hdiff a p ha0.1 h hp.2.le Hp (by rwa [abs_sub_comm])

#print axioms threshold_approx
end Hilbert18RankPhaseApprox
