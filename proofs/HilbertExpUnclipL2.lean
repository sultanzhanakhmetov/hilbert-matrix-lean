import HilbertExpClipMultiplication
import Mathlib.MeasureTheory.Function.LpSpace.Complete
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertExpUnclipL2
open HilbertExpClipMultiplication
set_option maxHeartbeats 1000000

theorem unclip_mem (δ : ℝ) (hδ : 0≤δ) (x : H) (M : ℝ) (hM : 0≤M)
    (Hbound : ∀ L (hL : 0≤L),‖W δ L hδ hL x‖≤M) :
    MemLp (fun t=>Real.exp (δ*max 0 t)*x t) 2 volume := by
  let f:=fun n:ℕ=>fun t:ℝ=>weight δ n t*x t
  let g:=fun t:ℝ=>Real.exp (δ*max 0 t)*x t
  have Hmeas (n:ℕ) : AEStronglyMeasurable (f n) volume :=
    (by unfold weight clip;fun_prop : Continuous (weight δ (n:ℝ))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
  have Hg : AEStronglyMeasurable g volume :=
    (by fun_prop : Continuous (fun t:ℝ=>Real.exp (δ*max 0 t))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)
  have Hlim : ∀ᵐ t:ℝ ∂volume,Tendsto (fun n=>f n t) atTop (𝓝 (g t)) := by
    filter_upwards with t
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩:=exists_nat_ge (max 0 t)
    filter_upwards [eventually_ge_atTop N] with n hn
    have h : max 0 t≤(n:ℝ) := hN.trans (Nat.cast_le.mpr hn)
    simp [f,g,weight,clip,min_eq_right h]
  have Hfatou := Lp.eLpNorm_lim_le_liminf_eLpNorm (p:=2) Hmeas g Hlim
  have Hnorm (n:ℕ) : eLpNorm (f n) 2 volume≤ENNReal.ofReal M := by
    have hn : 0≤(n:ℝ) := by positivity
    let z:=W δ n hδ hn x
    have H := Hbound n hn
    have He := eLpNorm_congr_ae (p:=2) (W_ae δ n hδ hn x)
    change eLpNorm (⇑z) 2 volume=eLpNorm (f n) 2 volume at He
    rw [← He]
    have Hfin := (Lp.memLp z).eLpNorm_lt_top
    have Hz : ENNReal.ofReal ‖z‖=eLpNorm (⇑z) 2 volume := by
      rw [Lp.norm_def,ENNReal.ofReal_toReal Hfin.ne]
    rw [← Hz]
    exact ENNReal.ofReal_le_ofReal H
  have Hliminf : atTop.liminf (fun n=>eLpNorm (f n) 2 volume)≤ENNReal.ofReal M := by
    apply liminf_le_of_le (by isBoundedDefault)
    intro b hb
    obtain ⟨n,hn⟩:=hb.exists
    exact hn.trans (Hnorm n)
  exact ⟨Hg,(Hfatou.trans Hliminf).trans_lt ENNReal.ofReal_lt_top⟩

#print axioms unclip_mem
end HilbertExpUnclipL2
