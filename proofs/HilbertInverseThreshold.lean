import HilbertInverseQuadAssembly
import HilbertForwardThreshold
open Filter Set
open scoped Topology ENNReal
namespace HilbertInverseThreshold
open HilbertForwardThreshold HilbertActualInverseWeight HilbertInverseQuadratureStep HilbertActualQuadrature HilbertTailFinal HilbertActualTailOperator HilbertOperatorRow HilbertLogCellPartition
set_option maxHeartbeats 1000000
theorem inverse_threshold (a α η Dz Du : ℝ) (ha : 0<a) (hα : 1/2≤α) (hη : 0<η) (hη' : η<1/2)
    (hDz : 0≤Dz) (hDu : 0≤Du) : ∃ C>0,∀ᶠ n:ℕ in atTop,∀ (u z z1 z2 : ℝ→ℝ)
    (U : ∀ t≥0,|u t|≤Du*Real.exp (-η*t))
    (Z : ∀ t≥0,|z t|≤Dz*Real.exp (-η*t) ∧ |z1 t|≤Dz*Real.exp (-η*t) ∧ |z2 t|≤Dz*Real.exp (-η*t))
    (Hz : ∀ t≥0,HasDerivWithinAt z (z1 t) (Ici 0) t)
    (Hz1 : ∀ t≥0,HasDerivWithinAt z1 (z2 t) (Ici 0) t)
    (HKu : ∀ t≥0,KuPoint a z t=u t),
    ∃ x y e:Seq,
      (∀ i,x i=sample (anchor α n) z i) ∧ (∀ i,y i=sample (anchor α n) u i) ∧
      (∀ i,e i=(1+t (anchor α n) i)*(Ring.inverse (Ktail a α hα n) y i-x i)) ∧
      ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨Q,hQ,HQ⟩:=forward_threshold a α η Dz ha hα hη hη' hDz
  obtain ⟨M,hM,HM⟩:=actual_weighted_inverse a α ha hα
  refine ⟨M*Q,by positivity,?_⟩
  filter_upwards [HQ,eventually_ge_atTop (2:ℕ)] with n Hn hn
  intro u z z1 z2 U Z Hz Hz1 HKu
  let N:=anchor α n
  have hN : 1≤N := by
    dsimp [N,anchor,HilbertActualWaveError.X]
    have H : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hp : 0<N := by linarith
  let w:=fun i:ℕ=>1+t N i
  have hw : ∀ i,1≤w i := fun i=>by dsimp [w];linarith [node_nonneg N hp i]
  obtain ⟨x,e,hx,he,hen⟩:=Hn z z1 z2 Z Hz Hz1
  obtain ⟨y,yw,hy,hyw,hyb⟩:=actual_sampling η Du hη hDu u U N hN
  obtain ⟨HK,B,hB,HB⟩:=HM n hN
  have he' (i:ℕ) : e i=w i*(Ktail a α hα n x i-y i) := by
    rw [he,hy]
    unfold sample
    rw [HKu _ (node_nonneg N hp i)]
  obtain ⟨e',hee',hen'⟩:=inverse_norm_bound (Ktail a α hα n) B HK w hw x y e HB he' M Q N hM.le hQ.le hp hB hen
  exact ⟨x,y,e',hx,hy,hee',hen'⟩


#print axioms inverse_threshold
end HilbertInverseThreshold
