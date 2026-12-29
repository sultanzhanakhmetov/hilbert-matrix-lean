import Hilbert18UniformPivotColumn
import Hilbert18UniformLemma51
import HilbertWeightedToPlain
import HilbertCriticalPivotColumn
import HilbertCriticalLemma51
import HilbertPivotPairing
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformPivotPairing
open HilbertPivotSampleNorm HilbertPivotInput HilbertPivotColumn HilbertPivotPairingError HilbertLemma51Threshold HilbertMidpointPairing HilbertReciprocalCoercivity CoerciveCompression HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertTailCompression HilbertTailPivot HilbertTailSchurEstimate HilbertPivotGeometry HilbertKernelRegularity HilbertLogCellPartition HilbertPivotPairing HilbertCriticalPivotColumn HilbertCriticalLemma51 HilbertCriticalCoercivity
set_option maxHeartbeats 1500000
open Hilbert18UniformPivotColumn Hilbert18UniformLemma51 Hilbert18UniformCoercivity Hilbert18UniformForwardInverse HilbertWeightedToPlain
theorem shifted_family_uniform (Pmax η:ℝ) (hmax:0≤Pmax) (hη:0<η) (hη':η<1/2) :
    ∃ D>0,∀ a∈Icc 0 Pmax,∀ d≥0,
      let u:=fun t=>plus a (t+d)
      let u1:=fun t=>deriv (plus a) (t+d)
      let u2:=fun t=>deriv (deriv (plus a)) (t+d)
      (∀ t≥0,|u t|≤D*Real.exp (-η*t) ∧ |u1 t|≤D*Real.exp (-η*t) ∧ |u2 t|≤D*Real.exp (-η*t)) ∧
      (∀ t≥0,HasDerivWithinAt u (u1 t) (Ici 0) t) ∧
      (∀ t≥0,HasDerivWithinAt u1 (u2 t) (Ici 0) t) := by
  obtain ⟨D,hD,HD⟩:=common_plus_bounds_uniform Pmax η hmax hη hη'
  refine ⟨D,hD,?_⟩
  intro a ha d hd
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro t ht
    have H:=HD a ha (t+d) (by linarith)
    have E : D*Real.exp (-η*(t+d))≤D*Real.exp (-η*t) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD.le
    exact ⟨H.1.trans E,H.2.1.trans E,H.2.2.trans E⟩
  · intro t ht
    have H : HasDerivAt (plus a) (deriv (plus a) (t+d)) (t+d) :=
      ((plus_smooth a 2).differentiable (by norm_num) (t+d)).hasDerivAt
    have Ht : HasDerivAt (fun x:ℝ=>x+d) 1 t := (hasDerivAt_id t).add_const d
    simpa only [Function.comp_def,mul_one] using (H.comp t Ht).hasDerivWithinAt (s:=Ici 0)
  · intro t ht
    have H : HasDerivAt (deriv (plus a)) (deriv (deriv (plus a)) (t+d)) (t+d) :=
      ((plus_smooth a 2).differentiable_deriv_two (t+d)).hasDerivAt
    have Ht : HasDerivAt (fun x:ℝ=>x+d) 1 t := (hasDerivAt_id t).add_const d
    simpa only [Function.comp_def,mul_one] using (H.comp t Ht).hasDerivWithinAt (s:=Ici 0)

theorem actual_pairing_uniform (Pmax α : ℝ) (hmax:0≤Pmax)  (hα:1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ a∈Icc 0 Pmax, 1≤anchor α n →
    let N:=anchor α n
    let z:=(shift 1).adjoint (Ktail a α hα n e0)
    let u:=fun t=>plus a (t+d N)
    ∃ (uH:LogEmbeddingHilbert.H) (q:ℝ→ℝ),
      ⇑uH=ᵐ[volume]HilbertHalflineInput.ext u ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) uH) ∧
      |⟪z,Ring.inverse (Ktail a α hα (n+1)) z⟫_ℝ-
        omega (HilbertActualWaveError.X α n) 0*(∫ t in Ioi (0:ℝ),u t*q t)|≤C/N^3 := by
  let η : ℝ:=1/4
  have hη:0<η:=by norm_num [η]
  have hη':η<1/2:=by norm_num [η]
  obtain ⟨D,hD,HD⟩:=shifted_family_uniform Pmax η hmax hη hη'
  obtain ⟨δ,Dq,C0,n0,hδ,hδη,hDq,hC0,Hinv⟩:=inverse_square_lemma_threshold_uniform Pmax α η D hmax hα hη hD.le
  obtain ⟨B,hB,HB⟩:=sample_norm_bound η hη
  obtain ⟨C1,hC1,Hcol⟩:=shifted_column_uniform Pmax α hmax hα
  obtain ⟨c,hc,_,HT⟩:=coercivity_frequency_uniform Pmax α hmax hα
  let Y:=B*D
  let M:=c⁻¹
  let C:=Y*C0+M*(2*Y*C1+C1^2)+52*D*Dq
  have hY:0≤Y:=by dsimp [Y];positivity
  have hM:0≤M:=by dsimp [M];positivity
  have hC:0<C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [Hcol,eventually_ge_atTop n0] with n Hn hn a ha hN
  have Htail:=(HT a ha).1
  dsimp only
  let N:=anchor α n
  let u:=fun t=>plus a (t+d N)
  let u1:=fun t=>deriv (plus a) (t+d N)
  let u2:=fun t=>deriv (deriv (plus a)) (t+d N)
  let z:=(shift 1).adjoint (Ktail a α hα n e0)
  let T:=Ring.inverse (Ktail a α hα (n+1))
  let w0:=sw (HilbertActualWaveError.X α n) 0
  have hN':1≤N:=hN
  have hp:0<N:=by linarith
  have hNp:1≤N+1:=by linarith
  have hNpos:0<N+1:=by linarith
  have hd:0≤d N:=(geometry_pivot N hN').1
  have ⟨HU,Hu,Hu1⟩:=HD a ha (d N) hd
  obtain ⟨uH,q,q1,q2,HuH,Heq,Hpt,Hq,Hq1,Hqb,Hsample⟩:=Hinv a ha u u1 u2 HU Hu Hu1
  obtain ⟨x,y,f,hx,hy,hf,hfn⟩:=Hsample (n+1) (by omega)
  rw [anchor_next] at hx hy hf hfn
  change (∀ j,x j=sample (N+1) q j) at hx
  change (∀ j,y j=sample (N+1) u j) at hy
  change (∀ j,f j=(1+t (N+1) j)^2*(T y j-x j)) at hf
  obtain ⟨e,hen,he⟩:=Hn a ha hN
  change ‖e‖≤C1/N^2 at hen
  have Hzn : z=w0 • (y+e) := by
    apply lp.ext
    funext i
    rw [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,lp.coeFn_add,Pi.add_apply,hy]
    exact he i
  have Hy : ‖y‖≤Y := HB (N+1) D hNp hD.le u y (fun t ht=>(HU t ht).1) hy
  have Hf : ‖T y-x‖≤C0/N^2 := by
    refine (plain_norm (fun j=>(1+t (N+1) j)^2) (fun j=>by nlinarith [node_nonneg (N+1) hNpos j]) (T y-x) f (fun j=>by simpa [lp.coeFn_sub,Pi.sub_apply] using hf j)).trans ?_
    refine hfn.trans ?_
    apply div_le_div_of_nonneg_left hC0.le (by positivity)
    nlinarith
  have Hnorm : ‖T‖≤M := inverse_bound _ c hc (Htail (n+1))
  have hinner := inner_difference T x y e M Y ‖x‖ (C1/N^2) (C0/N^2) Hnorm Hy le_rfl hen Hf
  have Hinner' : |⟪y+e,T (y+e)⟫_ℝ-⟪y,x⟫_ℝ|≤(Y*C0+M*(2*Y*C1+C1^2))/N^2 := by
    refine hinner.trans ?_
    have Hs : 1≤N^2:=by nlinarith
    have Hsq : (C1/N^2)^2≤C1^2/N^2 := by
      rw [div_pow]
      apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      nlinarith [sq_nonneg (N^2-1)]
    calc
      _ ≤ Y*(C0/N^2)+M*(2*Y*(C1/N^2)+C1^2/N^2) := by gcongr
      _ = _ := by ring
  have HUδ (t:ℝ) (ht:0≤t) :
      |u t|≤D*Real.exp (-δ*t) ∧ |u1 t|≤D*Real.exp (-δ*t) ∧ |u2 t|≤D*Real.exp (-δ*t) := by
    have H:=HU t ht
    have E : D*Real.exp (-η*t)≤D*Real.exp (-δ*t):=mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hD.le
    exact ⟨H.1.trans E,H.2.1.trans E,H.2.2.trans E⟩
  have Hpair:= (pairing δ D Dq hδ hD.le hDq.le u u1 u2 q q1 q2 HUδ Hqb Hu Hu1 Hq Hq1 (N+1) hNp).2
  rw [← inner_samples (N+1) hNp u q y x hy hx,abs_sub_comm] at Hpair
  have Hpair' : |⟪y,x⟫_ℝ-∫ t in Ioi (0:ℝ),u t*q t|≤52*D*Dq/N^2 := by
    refine Hpair.trans ?_
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith
  have Hcomb : |⟪y+e,T (y+e)⟫_ℝ-∫ t in Ioi (0:ℝ),u t*q t|≤C/N^2 := by
    calc
      _ ≤ |⟪y+e,T (y+e)⟫_ℝ-⟪y,x⟫_ℝ|+|⟪y,x⟫_ℝ-∫ t in Ioi (0:ℝ),u t*q t| := by
        rw [← show (⟪y+e,T (y+e)⟫_ℝ-⟪y,x⟫_ℝ)+(⟪y,x⟫_ℝ-∫ t in Ioi (0:ℝ),u t*q t)=⟪y+e,T (y+e)⟫_ℝ-∫ t in Ioi (0:ℝ),u t*q t by ring]
        exact abs_add_le _ _
      _ ≤ _ := (add_le_add Hinner' Hpair').trans_eq (by dsimp [C];ring)
  have hw0 : w0^2=omega (HilbertActualWaveError.X α n) 0 := by
    unfold w0 sw
    exact Real.sq_sqrt (by unfold omega HilbertActualWaveError.X; positivity)
  have hwpos:0≤omega (HilbertActualWaveError.X α n) 0:=by rw [← hw0];positivity
  have hwbound:omega (HilbertActualWaveError.X α n) 0≤1/N := by
    unfold omega
    simp only [Nat.cast_zero,add_zero]
    apply one_div_le_one_div_of_le hp
    unfold N anchor
    linarith
  refine ⟨uH,q,HuH,Heq,?_⟩
  change |⟪z,T z⟫_ℝ-omega (HilbertActualWaveError.X α n) 0*(∫ t in Ioi (0:ℝ),u t*q t)|≤C/N^3
  rw [Hzn,map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← pow_two,hw0,← mul_sub,abs_mul,abs_of_nonneg hwpos]
  calc
    _ ≤ (1/N)*(C/N^2) := mul_le_mul hwbound Hcomb (abs_nonneg _) (by positivity)
    _ = _ := by ring


#print axioms shifted_family_uniform
#print axioms actual_pairing_uniform
end Hilbert18UniformPivotPairing
