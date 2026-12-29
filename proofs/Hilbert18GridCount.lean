import Hilbert18LocalCount
import Hilbert18RootExistence
import Hilbert18PhaseLabels
open Filter Set Finset
open scoped Topology
namespace Hilbert18GridCount
open Hilbert18LocalCount Hilbert18RootExistence Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18PhaseRoots Hilbert18PhaseSlope Hilbert18Statement Hilbert18SortedSpectrum HilbertTailFinal HilbertPivotLogBounds Hilbert18ProbeControl
set_option maxHeartbeats 1800000

noncomputable def mCount (α A:ℝ) (n:ℕ):ℕ:=⌊A*Real.log (anchor α n)⌋₊

theorem grid_count (α A:ℝ) (ha:1/2≤α) (hA:0<A):
    ∀ᶠ n:ℕ in atTop,
      let L:=Real.log (anchor α n)
      let B:=Real.pi*A+2
      let m:=mCount α A n
      let P:=fun i:Fin (Fintype.card (Fin n))=>freqAt α n i∈Icc 0 B ∧ phaseL α L (freqAt α n i)≤(m:ℝ)*Real.pi
      (∀ j:Fin m,∃! i:Fin (Fintype.card (Fin n)),P i ∧ label (phaseL α L (freqAt α n i))=(j.val:ℤ)) ∧
      (∀ i:Fin (Fintype.card (Fin n)),P i→0≤label (phaseL α L (freqAt α n i)) ∧ label (phaseL α L (freqAt α n i))<(m:ℤ)) ∧
      MonotoneOn (fun i:Fin (Fintype.card (Fin n))=>label (phaseL α L (freqAt α n i))) {i|P i} ∧
      (∀ i j:Fin (Fintype.card (Fin n)),i≤j→P j→P i) := by
  let B0:=Real.pi*A+1
  let B:=Real.pi*A+2
  have hB0:0<B0:=by dsimp [B0];positivity
  have hB:0<B:=by dsimp [B];positivity
  have HB:B0<B:=by dsimp [B0,B];linarith
  obtain ⟨C,hC,HC⟩:=theta_slope_bound α B ha
  obtain ⟨D,hD,HD⟩:=root_cos_bound α B ha hB
  have HL:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  let T:=2*C+|theta α B0|+Real.pi+2
  have Hsmall:∀ᶠ n:ℕ in atTop,D/(anchor α n)^2<1/2:=by
    have Ht:=((tendsto_inv_atTop_zero.comp (anchor_tendsto α)).pow 2).const_mul D
    have Hlim:Tendsto (fun n:ℕ=>D/(anchor α n)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using Ht
    exact Hlim.eventually_lt_const (by norm_num)
  classical
  filter_upwards [local_count α B ha hB,existence_eventual α B ha hB,HD,Hsmall,HL.eventually_ge_atTop T,(anchor_tendsto α).eventually_ge_atTop 1] with n Hloc Hex Hcos Hsmall hL hN
  let L:=Real.log (anchor α n)
  let m:=mCount α A n
  have hL':T≤L:=hL
  have hLp:0<L:=by dsimp [T] at hL';linarith [Real.pi_pos,abs_nonneg (theta α B0)]
  have hL2:2*C≤L:=by dsimp [T] at hL';linarith [Real.pi_pos,abs_nonneg (theta α B0)]
  have hLπ:Real.pi/2<L:=by dsimp [T] at hL';linarith [Real.pi_pos,abs_nonneg (theta α B0)]
  have hNp:0<anchor α n:=by linarith
  have hm:(m:ℝ)≤A*L:=Nat.floor_le (mul_nonneg hA.le hLp.le)
  let φ:=phaseL α L
  have Hmono:StrictMonoOn φ (Icc 0 B):=phase_strict_mono α L B C ha hLp hL2 HC
  have Hmono0:StrictMonoOn φ (Icc 0 B0):=Hmono.mono (Icc_subset_Icc_right HB.le)
  have Hφ0:φ 0=if α=1/2 then 0 else -Real.pi/2:=by simp [φ,phaseL,theta_zero]
  have HφB0:(m:ℝ)*Real.pi<φ B0:=by
    have Hm:=mul_le_mul_of_nonneg_right hm Real.pi_pos.le
    unfold φ phaseL
    dsimp [B0,T] at hL' ⊢ Hm
    nlinarith [neg_abs_le (theta α (Real.pi*A+1)),Real.pi_pos]
  have Hpast(u:ℝ)(hu:u∈Icc 0 B0):u+Real.pi/(2*L)≤B:=by
    have H:Real.pi/(2*L)≤1:=(div_le_one (by positivity)).mpr (by linarith)
    dsimp [B,B0] at hu ⊢
    linarith [hu.2]
  have Hcenter(τ:ℝ)(h0:φ 0<τ)(h1:τ<φ B0):∃ u∈Ioo 0 B0,φ u=τ:=by
    have H:=intermediate_value_Icc hB0.le (phaseL_continuous α L ha).continuousOn
    obtain ⟨u,hu,He⟩:=H (show τ∈Icc (φ 0) (φ B0) from ⟨h0.le,h1.le⟩)
    exact ⟨u,⟨lt_of_le_of_ne hu.1 (Ne.symm (fun e=>by rw [e] at He;linarith)),lt_of_le_of_ne hu.2 (fun e=>by rw [e] at He;linarith)⟩,He⟩
  let P:=fun i:Fin (Fintype.card (Fin n))=>freqAt α n i∈Icc 0 B ∧ φ (freqAt α n i)≤(m:ℝ)*Real.pi
  have Haux(x:ℝ)(hx:x∈Icc 0 B0):x∈Icc 0 B:=Icc_subset_Icc_right HB.le hx
  have Hcount(j:Fin m):∃! i:Fin (Fintype.card (Fin n)),P i ∧ label (φ (freqAt α n i))=(j.val:ℤ):=by
    let τ:=center (j.val:ℤ)
    have Hj:(j.val:ℝ)+1≤m:=by exact_mod_cast j.isLt
    have hτ0:φ 0<τ-Real.pi/4:=by rw [Hφ0];dsimp [τ,Hilbert18PhaseLabels.center];push_cast;have Hnon:=mul_nonneg (Nat.cast_nonneg (α:=ℝ) j.val) Real.pi_pos.le;split_ifs <;> nlinarith only [Hnon,Real.pi_pos]
    have hτ1:τ+Real.pi/4<φ B0:=by
      have H:τ+Real.pi/4≤(m:ℝ)*Real.pi:=by dsimp [τ,Hilbert18PhaseLabels.center];push_cast;nlinarith [mul_le_mul_of_nonneg_right Hj Real.pi_pos.le,Real.pi_pos]
      exact H.trans_lt HφB0
    obtain ⟨x,hx,Hx⟩:=Hcenter _ hτ0 (by linarith [hτ1,Real.pi_pos])
    obtain ⟨y,hy,Hy⟩:=Hcenter _ (by linarith [hτ0,Real.pi_pos]) hτ1
    obtain ⟨u,hu,Hu⟩:=Hcenter τ (by linarith [hτ0,Real.pi_pos]) (by linarith [hτ1,Real.pi_pos])
    have hx0:=Ioo_subset_Icc_self hx
    have hy0:=Ioo_subset_Icc_self hy
    have hu0:=Ioo_subset_Icc_self hu
    have hxy:x<y:=by
      by_contra! H
      have Hm:=Hmono0.monotoneOn hy0 hx0 H
      linarith [Real.pi_pos]
    have hτcos:Real.cos τ=0:=center_cos_zero _
    obtain ⟨i,hi⟩:=Hex x (Haux x hx0) y (Haux y hy0) τ hxy hτcos Hx Hy
    have hi0:freqAt α n i∈Icc 0 B0:=⟨hx.1.le.trans hi.1.le,hi.2.le.trans hy.2.le⟩
    have Hf1:=Hmono0 hx0 hi0 hi.1
    have Hf2:=Hmono0 hi0 hy0 hi.2
    rw [Hx] at Hf1
    rw [Hy] at Hf2
    have Hlabel:label (φ (freqAt α n i))=(j.val:ℤ):=by
      unfold label
      apply Int.floor_eq_iff.mpr
      constructor
      · apply (le_div_iff₀ Real.pi_pos).mpr
        dsimp [τ,Hilbert18PhaseLabels.center] at Hf1
        push_cast at *
        linarith [Real.pi_pos]
      · apply (div_lt_iff₀ Real.pi_pos).mpr
        dsimp [τ,Hilbert18PhaseLabels.center] at Hf2
        push_cast at *
        linarith [Real.pi_pos]
    have Hcut:φ (freqAt α n i)≤(m:ℝ)*Real.pi:=by dsimp [τ,Hilbert18PhaseLabels.center] at Hf2;push_cast at *;nlinarith [mul_le_mul_of_nonneg_right Hj Real.pi_pos.le,Real.pi_pos]
    have Hcount:=(Hloc u (Haux u hu0) (by change Real.cos (φ u)=0;rw [Hu];exact hτcos) (Hpast u hu0)).1
    have Hi: i∈univ.filter (fun k:Fin (Fintype.card (Fin n))=>freqAt α n k∈Icc 0 B ∧ |φ (freqAt α n k)-φ u|≤Real.pi/2):=by
      apply mem_filter.mpr
      refine ⟨mem_univ _,Haux _ hi0,?_⟩
      rw [Hu]
      exact abs_le.mpr ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    refine ⟨i,⟨⟨Haux _ hi0,Hcut⟩,Hlabel⟩,?_⟩
    intro k hk
    have Hk:=center_distance (φ (freqAt α n k))
    rw [hk.2] at Hk
    change |φ (freqAt α n k)-τ|≤Real.pi/2 at Hk
    rw [← Hu] at Hk
    have Hmem:k∈univ.filter (fun k:Fin (Fintype.card (Fin n))=>freqAt α n k∈Icc 0 B ∧ |φ (freqAt α n k)-φ u|≤Real.pi/2):=mem_filter.mpr ⟨mem_univ _,hk.1.1,Hk⟩
    exact Finset.card_le_one.mp Hcount k Hmem i Hi
  have Hrange(i:Fin (Fintype.card (Fin n)))(hi:P i):0≤label (φ (freqAt α n i)) ∧ label (φ (freqAt α n i))<(m:ℤ):=by
    have Hφi:=Hmono ⟨le_rfl,hB.le⟩ hi.1 (freqAt_pos α n ha i)
    have Hcosi:=Hcos (freqAt α n i) hi.1 (U_zero_freq α n ha hNp i)
    have Hup:=label_upper _ m hi.2 (Hcosi.trans_lt (Hsmall.trans (by norm_num)))
    by_cases hhalf:α=1/2
    · rw [Hφ0,if_pos hhalf] at Hφi
      exact ⟨label_nonneg _ Hφi.le,Hup⟩
    · rw [Hφ0,if_neg hhalf] at Hφi
      have Hlow:=label_lower (φ (freqAt α n i)) (by linarith [Hφi])
      refine ⟨?_,Hup⟩
      by_contra! Hneg
      have Hlabel:label (φ (freqAt α n i))= -1:=by omega
      have Hdist:=center_distance (φ (freqAt α n i))
      rw [Hlabel,show Hilbert18PhaseLabels.center (-1)=-Real.pi/2 by norm_num [Hilbert18PhaseLabels.center] <;> ring] at Hdist
      have H0:Real.cos (φ 0)=0:=by rw [Hφ0,if_neg hhalf,show -Real.pi/2=-(Real.pi/2) by ring,Real.cos_neg,Real.cos_pi_div_two]
      have Hpast0:0+Real.pi/(2*L)≤B:=Hpast 0 ⟨le_rfl,hB0.le⟩
      exact (Hloc 0 ⟨le_rfl,hB.le⟩ H0 Hpast0).2 (lt_of_le_of_ne ha (Ne.symm hhalf)) rfl i hi.1 (by change |φ (freqAt α n i)-φ 0|≤Real.pi/2;rw [Hφ0,if_neg hhalf];exact Hdist)
  have Hdown(i j:Fin (Fintype.card (Fin n)))(hij:i≤j)(hj:P j):P i:=by
    have Hf:=frequencies_monotone n α ha hij
    have Hmem:freqAt α n i∈Icc 0 B:=⟨(freqAt_pos α n ha i).le,Hf.trans hj.1.2⟩
    exact ⟨Hmem,(Hmono.monotoneOn Hmem hj.1 Hf).trans hj.2⟩
  refine ⟨Hcount,Hrange,?_,Hdown⟩
  intro i hi j hj hij
  unfold label
  apply Int.floor_mono
  exact div_le_div_of_nonneg_right (Hmono.monotoneOn hi.1 hj.1 (frequencies_monotone n α ha hij)) Real.pi_pos.le

#print axioms grid_count
end Hilbert18GridCount
