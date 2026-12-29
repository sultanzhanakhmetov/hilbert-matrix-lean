import Hilbert18RankPhaseApprox
import Hilbert18FinRankBounds
import Hilbert18RankRounding
open Filter Set
open scoped Topology
namespace Hilbert18RankBracket
open Hilbert18RankPhaseApprox Hilbert18FinRankBounds Hilbert18RankRounding Hilbert18FirstProxy Hilbert18ThresholdLipschitz Hilbert18GridIndex Hilbert18GridCount Hilbert18RankFrequency Hilbert18PhaseRoots Hilbert18PhaseSlope Hilbert18PhaseLabels Hilbert18Statement Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18RelativeRankFinal Hilbert18RelativeThreshold Hilbert18ProbeControl HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 2000000

theorem theta_abs_lipschitz (α B C u v:ℝ) (ha:1/2≤α) (hu:u∈Icc 0 B) (hv:v∈Icc 0 B)
    (HC:∀ a∈Icc 0 B,|thetaSlope α a|≤C):|theta α v-theta α u|≤C*|v-u| := by
  rcases le_total u v with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact theta_lipschitz α B C u v ha hu hv h HC
  · rw [abs_sub_comm,abs_sub_comm v u,abs_of_nonneg (sub_nonneg.mpr h)]
    exact theta_lipschitz α B C v u ha hv hu h HC

theorem phase_abs_lipschitz (α B C L u v:ℝ) (ha:1/2≤α) (hL:0≤L) (hu:u∈Icc 0 B) (hv:v∈Icc 0 B)
    (HC:∀ a∈Icc 0 B,|thetaSlope α a|≤C):
    |phaseL α L v-phaseL α L u|≤(L+C)*|v-u| := by
  unfold phaseL
  rw [show L*v+theta α v-(L*u+theta α u)=L*(v-u)+(theta α v-theta α u) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hL]
  exact (add_le_add_left (theta_abs_lipschitz α B C u v ha hu hv HC) _).trans_eq (by ring)

theorem rank_bracket (α ε:ℝ) (ha:1/2≤α) (hε:0<ε) (hε1:ε<1):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ hn:0<n,
      let N:=anchor α n
      let X:=Xi α ε (Real.log N)
      0≤X-C/N^2 ∧ ⌊X-C/N^2⌋₊≤thresholdRank n hn α ε ∧ thresholdRank n hn α ε≤⌊X+C/N^2⌋₊ := by
  let b:=g ε 1
  let a0:=g ε 0
  have hb:0<b:=g_pos ε 1 hε hε1
  have ha0:0<a0:=g_pos ε 0 hε hε1
  let A:ℝ:=(b+1)/Real.pi
  let B:=Real.pi*A+2
  have hA:0<A:=by dsimp [A];positivity
  have hB:0<B:=by dsimp [B];positivity
  have HB:b<B:=by dsimp [B,A];field_simp [Real.pi_ne_zero];nlinarith [Real.pi_pos]
  obtain ⟨K,hK,HK⟩:=threshold_approx α ε ha hε hε1
  obtain ⟨D,hD,HD⟩:=root_cos_bound α B ha hB
  obtain ⟨S,hS,HS⟩:=theta_slope_bound α B ha
  let T:=Real.pi/2+S*B
  have HT(t:ℝ)(ht:t∈Icc 0 B):|theta α t|≤T:=by
    have H:=theta_lipschitz α B S 0 t ha ⟨le_rfl,hB.le⟩ ht ht.1 HS
    rw [sub_zero] at H
    have H0:|theta α 0|≤Real.pi/2:=by
      rw [theta_zero]
      split_ifs
      · rw [abs_zero];positivity
      · rw [abs_of_nonpos (by linarith [Real.pi_pos])];ring_nf;linarith
    have E:theta α t=theta α t-theta α 0+theta α 0:=by ring
    nth_rw 1 [E]
    exact (abs_add_le _ _).trans (by dsimp [T];nlinarith [mul_le_mul_of_nonneg_left ht.2 hS])
  let c:ℝ:=(Real.pi/2*D+(1+S)*K)/Real.pi
  let C:=c+1
  have hc:0<c:=by dsimp [c];positivity
  have hC:0<C:=by dsimp [C];positivity
  let L0:=1+2*S+T+Real.pi*(C+2)+(T+Real.pi*C+1)/a0
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  refine ⟨C,hC,?_⟩
  classical
  filter_upwards [HK,HD,grid_index α A ha hA,Hlog.eventually_ge_atTop L0,(anchor_tendsto α).eventually_ge_atTop 1] with n Hk Hd Hgrid hL hN hn
  let N:=anchor α n
  let L:=Real.log N
  let m:=mCount α A n
  let t:=g ε (freqAt α n (firstIndex n hn))
  let q:=g ε (proxy α L)
  let φ:=phaseL α L
  let X:=Xi α ε L
  have hNp:0<N:=by linarith
  have hN2:0<N^2:=sq_pos_of_pos hNp
  have hN21:1≤N^2:=by nlinarith [show 1≤N from hN]
  have hL0:L0≤L:=hL
  have hT:0≤T:=by dsimp [T];positivity
  have Hplus:0≤(T+Real.pi*C+1)/a0:=by positivity
  have hL1:1≤L:=by dsimp [L0] at hL0;linarith [mul_nonneg Real.pi_pos.le (show 0≤C+2 by linarith)]
  have hLp:0<L:=by linarith
  have hLC:2*S≤L:=by dsimp [L0] at hL0;linarith [mul_nonneg Real.pi_pos.le (show 0≤C+2 by linarith)]
  have hmlo:A*L-1<(m:ℝ):=by
    have H:=Nat.lt_floor_add_one (A*L)
    change A*L<(m:ℝ)+1 at H
    linarith
  have hmπ:(b+1)*L-Real.pi<(m:ℝ)*Real.pi:=by
    have H:=mul_lt_mul_of_pos_right hmlo Real.pi_pos
    have EA:Real.pi*A=b+1:=by dsimp [A];field_simp [Real.pi_ne_zero]
    calc
      _ = (A*L-1)*Real.pi:=by linear_combination -L*EA
      _ < _:=H
  obtain ⟨ht,hq,_,_,Htq⟩:=Hk hn
  have htB:t∈Icc 0 B:=⟨ha0.le.trans ht.1,ht.2.trans HB.le⟩
  have hqB:q∈Icc 0 B:=⟨ha0.le.trans hq.1,hq.2.trans HB.le⟩
  have Hθt:=HT t htB
  have Hθq:=HT q hqB
  have HupperL:T+Real.pi*(C+2)<L:=by dsimp [L0] at hL0;linarith
  have HlowerL:(T+Real.pi*C+1)/a0≤L:=by dsimp [L0] at hL0;linarith [mul_nonneg Real.pi_pos.le (show 0≤C+2 by linarith)]
  have HLa:T+Real.pi*C+1≤L*a0:=(div_le_iff₀ ha0).mp HlowerL
  have HcutPhase:φ t<(m:ℝ)*Real.pi:=by
    unfold φ phaseL
    have H:=mul_le_mul_of_nonneg_left ht.2 hLp.le
    nlinarith [le_abs_self (theta α t),hmπ,HupperL,show 0≤Real.pi*C from mul_nonneg Real.pi_pos.le hC.le]
  have HXi: X=φ q/Real.pi+1/2:=rfl
  have Hxlo: C≤X:=by
    rw [HXi]
    have Hq:=mul_le_mul_of_nonneg_left hq.1 hLp.le
    have H0:Real.pi*C≤φ q:=by unfold φ phaseL;nlinarith [neg_abs_le (theta α q)]
    have H1: C≤φ q/Real.pi:=(le_div_iff₀ Real.pi_pos).mpr (by linarith)
    linarith
  have Hxhi:X+C<(m:ℝ):=by
    rw [HXi]
    have Hq:=mul_le_mul_of_nonneg_left hq.2 hLp.le
    have H0:φ q+Real.pi*(C+1/2)<(m:ℝ)*Real.pi:=by unfold φ phaseL;nlinarith [le_abs_self (theta α q),hmπ,HupperL,Real.pi_pos]
    have H1:= (div_lt_iff₀ Real.pi_pos).mpr H0
    rw [add_div, mul_div_cancel_left₀ _ Real.pi_ne_zero] at H1
    linarith
  have hsmall:C/N^2≤C:=div_le_self hC.le hN21
  have Hxl:0≤X-C/N^2:=by linarith
  have Hfloor:⌊X-C/N^2⌋₊≤m:=by
    apply Nat.floor_le_of_le
    linarith [Hxhi,show 0≤C/N^2 by positivity]
  have HphaseMono:StrictMonoOn φ (Icc 0 B):=phase_strict_mono α L B S ha hLp hLC HS
  obtain ⟨Hiff,Hcard,Hlabel⟩:=Hgrid
  let P:=fun i:Fin (Fintype.card (Fin n))=>freqAt α n i<t
  let V:=fun i:Fin (Fintype.card (Fin n))=>(φ (freqAt α n i)-φ t)/Real.pi
  have Hcut(i:Fin (Fintype.card (Fin n)))(hi:P i):i.val<m:=by
    have Hmem:freqAt α n i∈Icc 0 B:=⟨(freqAt_pos α n ha i).le,hi.le.trans htB.2⟩
    exact (Hiff i).mp ⟨Hmem,(HphaseMono Hmem htB hi).le.trans HcutPhase.le⟩
  have Hdec(i:Fin (Fintype.card (Fin n)))(hi:i.val<m):P i↔V i<0:=by
    have Hmem:freqAt α n i∈Icc 0 B:=((Hiff i).mpr hi).1
    unfold P V
    rw [div_lt_iff₀ Real.pi_pos,zero_mul,sub_neg]
    exact (HphaseMono.lt_iff_lt Hmem htB).symm
  have Hqt:|φ t-φ q|≤(1+S)*K/N^2:=by
    have H:=phase_abs_lipschitz α B S L q t ha hLp.le hqB htB HS
    have H1:(L+S)≤(1+S)*L:=by nlinarith [mul_nonneg hS (sub_nonneg.mpr hL1)]
    refine H.trans ((mul_le_mul (H1) Htq (abs_nonneg _) (by positivity)).trans ?_)
    have E:(1+S)*L*(K/(N^2*L^2))=(1+S)*K/(N^2*L):=by field_simp [hNp.ne',hLp.ne'] <;> ring
    rw [E]
    exact (div_le_div_of_nonneg_left (by positivity) hN2 (by nlinarith [mul_le_mul_of_nonneg_right hL1 hN2.le]))
  have Happ(i:Fin (Fintype.card (Fin n)))(hi:i.val<m):
      |V i-((i.val:ℝ)+1-X)|≤c/N^2:=by
    have Hmem:freqAt α n i∈Icc 0 B:=((Hiff i).mpr hi).1
    have Hc:=Hd (freqAt α n i) Hmem (U_zero_freq α n ha hNp i)
    have Hnear:=near_label _ _ Hc
    rw [Hlabel i hi] at Hnear
    change |φ (freqAt α n i)-Hilbert18PhaseLabels.center (i.val:ℤ)|≤_ at Hnear
    unfold V
    rw [HXi]
    have E:(φ (freqAt α n i)-φ t)/Real.pi-((i.val:ℝ)+1-(φ q/Real.pi+1/2))=
      ((φ (freqAt α n i)-Hilbert18PhaseLabels.center (i.val:ℤ))-(φ t-φ q))/Real.pi:=by unfold Hilbert18PhaseLabels.center;push_cast;field_simp [Real.pi_ne_zero];ring
    rw [E,abs_div,abs_of_pos Real.pi_pos]
    refine (div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add Hnear Hqt)) Real.pi_pos.le).trans_eq ?_
    dsimp [c];ring
  have Hrank:=phase_rank_bounds_fin (Fintype.card (Fin n)) m P X (c/N^2) (C/N^2) V
    (by positivity) (div_lt_div_of_pos_right (by dsimp [C];linarith) hN2) Hxl Hfloor Hcard Happ Hdec Hcut
  exact ⟨Hxl,Hrank⟩

#print axioms theta_abs_lipschitz
#print axioms phase_abs_lipschitz
#print axioms rank_bracket
end Hilbert18RankBracket
