import Hilbert18RankLipschitz
import Hilbert18FirstProxy
import Hilbert18ThresholdLipschitz
open Filter Set
open scoped Topology
namespace Hilbert18XiIncrement
open Hilbert18RankLipschitz Hilbert18RankPhaseApprox Hilbert18FirstProxy Hilbert18ThresholdLipschitz Hilbert18RelativeThreshold Hilbert18PhaseRoots Hilbert18Statement HilbertPivotLogBounds HilbertPivotColumn HilbertPivotGeometry HilbertTailFinal
set_option maxHeartbeats 1700000

theorem xi_increment (α ε:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1):
    ∃ c>0,∀ᶠ n:ℕ in atTop,
      Xi α ε (Real.log (anchor α (n+1)))-Xi α ε (Real.log (anchor α n))≥c/(anchor α n) := by
  obtain ⟨C,hC,K,hK,H⟩:=proxy_eventual α ha
  obtain ⟨D,hD,HD⟩:=g_quadratic_lipschitz ε hε hε1
  obtain ⟨S,hS,HS⟩:=theta_slope_bound α 1 ha
  let b:=g ε 1
  let a0:=g ε 0
  have hb:0<b:=g_pos ε 1 hε hε1
  have ha0:0<a0:=g_pos ε 0 hε hε1
  obtain ⟨T,hT,HT⟩:=theta_slope_bound α b ha
  obtain ⟨n0,H0⟩:=eventually_atTop.mp H
  let L0:=2*S+T+2+8*D*C^2/a0
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  refine ⟨a0/(4*Real.pi),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (max n0 1),Hlog.eventually_ge_atTop L0,(anchor_tendsto α).eventually_ge_atTop 1] with n hn hL hN
  let N:=anchor α n
  let L:=Real.log N
  let L':=Real.log (anchor α (n+1))
  let d:=L'-L
  have hNp:0<N:=by linarith
  have hN':1≤N:=hN
  have Hd:d=ell N:=by
    dsimp [d,L',L,N]
    rw [anchor_next,ell,Real.log_div (by linarith : anchor α n+1≠0) hNp.ne']
  have hdpos:0<d:= by rw [Hd];exact (by positivity : 0<1/(2*N)).trans_le (ell_bounds _ hN).1
  have hL0:L0≤L:=hL
  have hL1:1≤L:=by dsimp [L0] at hL0;linarith [show 0≤8*D*C^2/a0 by positivity]
  have hLp:0<L:=by linarith
  have hLle:L≤L':=by dsimp [d] at hdpos;linarith
  have hL'p:0<L':=hLp.trans_le hLle
  have hL'S:2*S≤L':=by dsimp [L0] at hL0;linarith [show 0≤8*D*C^2/a0 by positivity]
  have hL'T:T≤L':=by dsimp [L0] at hL0;linarith [show 0≤8*D*C^2/a0 by positivity]
  have hLm:8*D*C^2/a0≤L:=by dsimp [L0] at hL0;linarith
  have hbig:8*D*C^2≤a0*L^2:=by
    have H1:8*D*C^2≤L*a0:=(div_le_iff₀ ha0).mp hLm
    have H2:=mul_le_mul_of_nonneg_right hL1 (mul_nonneg hLp.le ha0.le)
    nlinarith
  have hn0:n0≤n:=(le_max_left _ _).trans hn
  have hnp:0<n:=lt_of_lt_of_le (by norm_num : 0<1) ((le_max_right _ _).trans hn)
  obtain ⟨hp,_,Hphase,Hp,_,_⟩:=H0 n hn0 hnp
  obtain ⟨hp',_,Hphase',Hp',_,_⟩:=H0 (n+1) (by omega) (by omega)
  let p:=proxy α L
  let p':=proxy α L'
  have hpm:p∈Icc 0 1:=Ioo_subset_Icc_self hp
  have hp'm:p'∈Icc 0 1:=Ioo_subset_Icc_self hp'
  have Hφ:phaseL α L' p-phaseL α L' p'=d*p:=by
    change phaseL α L p=Real.pi/2 at Hphase
    change phaseL α L' p'=Real.pi/2 at Hphase'
    rw [Hphase']
    unfold phaseL at Hphase ⊢
    dsimp [d]
    linarith [show L'*p-L*p=(L'-L)*p by ring]
  have Hpos:0<d*p:=mul_pos hdpos hp.1
  have Hmono:=phase_strict_mono α L' 1 S ha hL'p hL'S HS
  have Hpord:p'<p:=by
    by_contra! H
    have HH:=Hmono.monotoneOn hpm hp'm H
    linarith [Hφ]
  have Hpd: p-p'≤2*d*p/L':=by
    have H:=phase_lower_lipschitz α L' 1 S ha hL'S HS p' p hp'm hpm Hpord.le
    rw [Hφ] at H
    exact (le_div_iff₀ hL'p).mpr (by nlinarith)
  let q:=g ε p
  let q':=g ε p'
  have Hq:=HD p' p hp'.1.le Hpord.le hp.2.le
  have Hq0:0≤q-q':=Hq.1
  have HqB:q∈Icc 0 b:=⟨(g_pos ε p hε hε1).le,g_monotone_nonneg ε p 1 hε hε1 hp.1.le hp.2.le⟩
  have Hq'B:q'∈Icc 0 b:=⟨(g_pos ε p' hε hε1).le,g_monotone_nonneg ε p' 1 hε hε1 hp'.1.le hp'.2.le⟩
  have Hqa:a0≤q:=g_monotone_nonneg ε 0 p hε hε1 le_rfl hp.1.le
  have Hdp:q-q'≤2*D*C^2*d/(L^2*L'):=by
    change p≤C/L at Hp
    refine Hq.2.trans ((mul_le_mul_of_nonneg_left Hpd (mul_nonneg hD.le (show 0≤p from hp.1.le))).trans ?_)
    calc
      _ = 2*D*d*p^2/L':=by ring
      _ ≤ 2*D*d*(C/L)^2/L':=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.1.le Hp 2) (by positivity)) hL'p.le
      _ = _:=by ring
  have Hphi:=phase_abs_lipschitz α b T L' q' q ha hL'p.le Hq'B HqB HT
  rw [abs_of_nonneg Hq0] at Hphi
  have Hphib:(L'+T)*(q-q')≤4*D*C^2*d/L^2:=by
    refine (mul_le_mul (show L'+T≤2*L' by linarith) Hdp Hq0 (by positivity)).trans_eq ?_
    field_simp [hL'p.ne',hLp.ne'] <;> ring
  have Hloss:4*D*C^2*d/L^2≤a0*d/2:=by
    apply (div_le_iff₀ (sq_pos_of_pos hLp)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hbig hdpos.le]
  have Hshift:phaseL α L' q-phaseL α L q=d*q:=by unfold phaseL;dsimp [d];ring
  have Hphaseinc: a0*d/2≤phaseL α L' q'-phaseL α L q:=by
    have HE:phaseL α L' q-phaseL α L' q'≤a0*d/2:=(le_abs_self _).trans (Hphi.trans (Hphib.trans Hloss))
    nlinarith [mul_le_mul_of_nonneg_left Hqa hdpos.le,Hshift,HE]
  change a0/(4*Real.pi)/N≤Xi α ε L'-Xi α ε L
  unfold Xi
  have Hδ:1/(2*N)≤d:=by rw [Hd];exact (ell_bounds _ hN).1
  change _≤phaseL α L' q'/Real.pi+1/2-(phaseL α L q/Real.pi+1/2)
  have Hinc : a0*d/2/Real.pi≤(phaseL α L' q'-phaseL α L q)/Real.pi:=div_le_div_of_nonneg_right Hphaseinc Real.pi_pos.le
  have Hc : a0/(4*Real.pi)/N≤a0*d/2/Real.pi:=by
    have H:=mul_le_mul_of_nonneg_left Hδ ha0.le
    calc
      _ = a0*(1/(2*N))/2/Real.pi:=by ring
      _ ≤ _:=div_le_div_of_nonneg_right (div_le_div_of_nonneg_right H (by norm_num)) Real.pi_pos.le
  exact (Hc.trans Hinc).trans_eq (by ring)

#print axioms xi_increment
end Hilbert18XiIncrement
