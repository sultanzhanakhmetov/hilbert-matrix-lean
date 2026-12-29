import Hilbert18ProbeControl
import Hilbert18FrequencyZeros
open Filter Set Finset
open scoped Topology
namespace Hilbert18LocalCount
open Hilbert18ProbeControl Hilbert18CosineRootControl Hilbert18RootCountProduct Hilbert18ProbeUpper Hilbert18RootProductBound Hilbert18SelectedRatio Hilbert18FrequencyZeros Hilbert18AmplitudeContinuous Hilbert18PhaseRoots HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

theorem probe_properties (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∀ᶠ n:ℕ in atTop,∀ u∈Icc 0 B,Real.cos (phaseL α (Real.log (anchor α n)) u)=0 →
      u+Real.pi/(2*Real.log (anchor α n))≤B →
      let d:=Real.pi/(6*Real.log (anchor α n))
      (∀ t∈Icc (u+d) (u+3*d),U α n t≠0) ∧ mid (U α n) (u+2*d) d≤8/5 := by
  have Hlog := Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [probe_uniform α B ha hB,Hlog.eventually_ge_atTop 1] with n Hn hL u hu hτ hB2
  let L:=Real.log (anchor α n)
  let d:=Real.pi/(6*L)
  let A:=regularAmplitude α u
  have hL':1≤L:=hL
  have hLp:0<L:=by linarith
  have hd:0<d:=by dsimp [d];positivity
  have hA:0<A:=regularAmplitude_pos α u ha
  have E3:3*d=Real.pi/(2*L):=by dsimp [d];ring
  have H(s:ℝ)(hs:s∈Icc 0 (Real.pi/2)):abs (abs (U α n (u+s/L))/A-Real.sin s)≤1/200:=by
    apply Hn u hu hτ s hs
    change u+s/L∈Icc 0 B
    exact ⟨by linarith [hu.1,div_nonneg hs.1 hLp.le],(add_le_add_left (div_le_div_of_nonneg_right hs.2 hLp.le) u).trans (by simpa [div_div] using hB2)⟩
  refine ⟨?_,?_⟩
  · intro t ht Hzero
    let s:=(t-u)*L
    have hs1:Real.pi/6≤s:=by
      have HH:=mul_le_mul_of_nonneg_right (show d≤t-u by linarith [ht.1]) hLp.le
      dsimp [s]
      have Hd:d*L=Real.pi/6:=by dsimp [d];field_simp
      linarith
    have hs2:s≤Real.pi/2:=by
      have HH:=mul_le_mul_of_nonneg_right (show t-u≤3*d by linarith [ht.2]) hLp.le
      dsimp [s]
      have Hd:3*d*L=Real.pi/2:=by rw [E3];field_simp
      linarith
    have Hs:=H s ⟨by linarith [hs1,Real.pi_pos],hs2⟩
    have Es:u+s/L=t:=by dsimp [s];field_simp;ring
    rw [Es,Hzero,abs_zero,zero_div,zero_sub,abs_neg] at Hs
    have Hsin:1/2≤Real.sin s:=by
      rw [← Real.sin_pi_div_six]
      exact Real.monotoneOn_sin ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩ ⟨by linarith [Real.pi_pos],hs2⟩ hs1
    linarith [le_abs_self (Real.sin s)]
  · change mid (U α n) (u+2*d) d≤8/5
    apply probe_numeric _ _ _ A hA
    · have HE:=H (Real.pi/6) ⟨by positivity,by linarith [Real.pi_pos]⟩
      rw [Real.sin_pi_div_six] at HE
      simpa only [show u+2*d-d=u+(Real.pi/6)/L by dsimp [d];ring] using HE
    · have HE:=H (Real.pi/3) ⟨by positivity,by linarith [Real.pi_pos]⟩
      rw [Real.sin_pi_div_three] at HE
      simpa only [show u+2*d=u+(Real.pi/3)/L by dsimp [d];ring] using HE
    · have HE:=H (Real.pi/2) ⟨by positivity,le_rfl⟩
      rw [Real.sin_pi_div_two] at HE
      simpa only [show u+2*d+d=u+(Real.pi/2)/L by dsimp [d];ring] using HE

theorem local_count (α B:ℝ) (ha:1/2≤α) (hB:0<B):
    ∀ᶠ n:ℕ in atTop,∀ u∈Icc 0 B,Real.cos (phaseL α (Real.log (anchor α n)) u)=0 →
      u+Real.pi/(2*Real.log (anchor α n))≤B →
        ((univ.filter (fun i:Fin (Fintype.card (Fin n))=>freqAt α n i∈Icc 0 B ∧ |phaseL α (Real.log (anchor α n)) (freqAt α n i)-phaseL α (Real.log (anchor α n)) u|≤Real.pi/2)).card≤1 ∧
        (α>1/2 → u=0 → ∀ i:Fin (Fintype.card (Fin n)),freqAt α n i∈Icc 0 B → |phaseL α (Real.log (anchor α n)) (freqAt α n i)-phaseL α (Real.log (anchor α n)) u|≤Real.pi/2 → False)) := by
  classical
  obtain ⟨K,hK,HK⟩:=thin_root_eventual α B ha hB
  obtain ⟨η,hη,Hη⟩:=scaledRatio_lower (Real.pi/6) (by positivity)
  have HT:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  have Hsmall:∀ᶠ n:ℕ in atTop,K/(anchor α n)^2<η:=by
    have Ht:=((tendsto_inv_atTop_zero.comp (anchor_tendsto α)).pow 2).const_mul K
    have Hlim:Tendsto (fun n:ℕ=>K/(anchor α n)^2) atTop (𝓝 0):=by simpa [div_eq_mul_inv,inv_pow] using Ht
    exact Hlim.eventually_lt_const hη
  filter_upwards [HK,probe_properties α B ha hB,Hsmall,HT.eventually_gt_atTop (1/η),(anchor_tendsto α).eventually_ge_atTop 1] with n Hthin Hprobe Hsmall hL hN u hu hτ hB2
  let L:=Real.log (anchor α n)
  let d:=Real.pi/(6*L)
  have hL':1/η<L:=hL
  have hLp:0<L:=(by positivity : 0<1/η).trans hL'
  have hd:0<d:=by dsimp [d];positivity
  have hNl:0<anchor α n:=by linarith
  obtain ⟨Hno,Hup⟩:=Hprobe u hu hτ hB2
  have Hnot(i:Fin (Fintype.card (Fin n))):freqAt α n i<u+2*d-d ∨ u+2*d+d<freqAt α n i := by
    by_contra! H
    have Hmem:freqAt α n i∈Icc (u+d) (u+3*d):=⟨by linarith [H.1],by linarith [H.2]⟩
    exact Hno _ Hmem (U_zero_freq α n ha hNl i)
  have Hsel(i:Fin (Fintype.card (Fin n))) (hi:freqAt α n i∈Icc 0 B)
      (hnear:|phaseL α L (freqAt α n i)-phaseL α L u|≤Real.pi/2):
      13/10≤mid (minus (freqAt α n i)) (u+2*d) d:=by
    let e:=L*(freqAt α n i-u)
    have Ht:=Hthin (freqAt α n i) hi u hu (U_zero_freq α n ha hNl i) hτ hnear
    change |freqAt α n i-u|≤K/((anchor α n)^2*L) at Ht
    have He:|e|<η:=by
      dsimp [e]
      rw [abs_mul,abs_of_pos hLp]
      exact ((mul_le_mul_of_nonneg_left Ht hLp.le).trans_eq (by field_simp [hLp.ne',hNl.ne'] <;> ring)).trans_lt Hsmall
    have Hl:|1/L|<η:=by
      rw [abs_of_pos (by positivity : 0<1/L)]
      exact (div_lt_iff₀ hLp).mpr (by have H:1<L*η:=(div_lt_iff₀ hη).mp hL';linarith)
    have HH:=Hη (1/L) e Hl He
    rw [← scaledRatio_identity _ _ _ u (by positivity : 0<1/L)] at HH
    have Ee:u+1/L*e=freqAt α n i:=by dsimp [e];field_simp [hLp.ne'];ring
    rw [Ee] at HH
    convert HH using 2 <;> dsimp [d] <;> ring
  have Hcard:=no_two_selected α n ha hN (u+2*d) d (by linarith [hu.1]) hd.le Hnot Hup
  refine ⟨(Finset.card_le_card (t:=univ.filter fun i=>13/10≤mid (minus (freqAt α n i)) (u+2*d) d) ?_).trans Hcard,?_⟩
  · intro i hi
    have H:=mem_filter.mp hi
    exact mem_filter.mpr ⟨mem_univ _,Hsel i H.2.1 H.2.2⟩
  · intro hα hu0 i hi hnear
    have H:=Hsel i hi hnear
    subst u
    simp only [zero_add] at H Hnot Hup
    exact (not_le_of_gt (no_selected_artificial α n hα hN d hd Hnot Hup i)) H

#print axioms probe_properties
#print axioms local_count
end Hilbert18LocalCount
