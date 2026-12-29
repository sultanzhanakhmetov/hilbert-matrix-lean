import HilbertCriticalMidpoint
import HilbertCriticalSquareInverse
import HilbertCriticalSquareTail
import HilbertSquareSampling
import HilbertCriticalTail
import HilbertCriticalInverseWeight
import HilbertInverseThreshold
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalSquareForwardInverse
open HilbertActualQuadrature HilbertActualTailOperator HilbertWeightedQuadrature HilbertTailFinal HilbertKernelRegularity HilbertKernelCellBounds HilbertKernelMidpointSum HilbertLogCellPartition HilbertSamplingNorm HilbertOperatorRow HilbertForwardThreshold HilbertInverseThreshold HilbertActualInverseWeight HilbertInverseQuadratureStep HilbertCriticalMidpoint HilbertCriticalTail HilbertCriticalInverseWeight
open HilbertCriticalSquareInverse HilbertCriticalSquareTail HilbertSquareSampling
set_option maxHeartbeats 1500000
theorem forward_square_threshold_crit (α η D : ℝ)  (hα : 1/2≤α) (hη : 0<η) (hη' : η<1/2) (hD : 0≤D)
    : ∃ C>0,∀ᶠ n:ℕ in atTop,∀ (u u1 u2 : ℝ→ℝ)
    (U : ∀ z≥0,|u z|≤D*Real.exp (-η*z) ∧ |u1 z|≤D*Real.exp (-η*z) ∧ |u2 z|≤D*Real.exp (-η*z))
    (Hu : ∀ z≥0,HasDerivWithinAt u (u1 z) (Ici 0) z)
    (Hu1 : ∀ z≥0,HasDerivWithinAt u1 (u2 z) (Ici 0) z),
    ∃ x e : Seq,
      (∀ j,x j=sample (anchor α n) u j) ∧
      (∀ i,e i=(1+t (anchor α n) i)^2*(Ktail 0 α hα n x i-sample (anchor α n) (KuPoint 0 u) i)) ∧ ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨Dk,hDk,K⟩:=common_plus_bounds 0 η hη hη'
  obtain ⟨C0,hC0,HC⟩:=square_tail_lemma α hα
  obtain ⟨C1,hC1,HQ⟩:=square_weighted_quad η hη
  let Q:=C0+65*Dk*D*Real.exp (2*η)
  have hQ : 0<Q := by dsimp [Q];positivity
  refine ⟨C1*Q*(D+1),by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (2:ℕ)] with n Hn hn
  intro u u1 u2 U Hu Hu1
  let N:=anchor α n
  have hN : 1≤N := by
    dsimp [N,anchor,HilbertActualWaveError.X]
    have H : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hp : 0<N := by linarith
  obtain ⟨A,B,hA,hB,HA,HB⟩:=Hn
  have HB' (i j:ℕ) : B (lp.single 2 j 1) i=((1+t N i)/(1+t N j))^2*A (lp.single 2 j 1) i := by
    rw [HA i j,HB i j,sample_weight α n i hN,sample_weight α n j hN]
  obtain ⟨x,y,hx,hy,hybound⟩:=square_actual_sampling η D hη hD u (fun z hz=>(U z hz).1) N hN
  let v:=sample N (KuPoint 0 u)
  let d:=fun i:ℕ=>x i+Real.sqrt (1/X N i)*(∑' j:ℕ,kernel 0 (t N i-t N j)*u (t N j)/X N j)
  have Hq (i:ℕ) := quad_sum_crit η Dk D hη hDk.le hD K u u1 u2 U Hu Hu1 N hN i
  have hrow (i:ℕ) : Ktail 0 α hα n x i-A x i=d i := residual_row 0 α hα n i hN u x hx A HA (Hq i).1
  have hB' : ‖B‖≤Q/N^2 := hB.trans (div_le_div_of_nonneg_right (by dsimp [Q];exact le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have hquad (i:ℕ) : |d i-v i|≤Q/N^2*Real.sqrt (1/X N i)*Real.exp (-η*t N i) := by
    dsimp [d,v,KuPoint,sample]
    rw [hx i]
    unfold sample
    rw [show Real.sqrt (1/X N i)*u (t N i)+Real.sqrt (1/X N i)*(∑' j:ℕ,kernel 0 (t N i-t N j)*u (t N j)/X N j)-
      Real.sqrt (1/X N i)*(u (t N i)+∫ z in Ioi (0:ℝ),kernel 0 (t N i-z)*u z)=
      Real.sqrt (1/X N i)*((∑' j:ℕ,kernel 0 (t N i-t N j)*u (t N j)/X N j)-
       ∫ z in Ioi (0:ℝ),kernel 0 (t N i-z)*u z) by ring]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (Hq i).2 (Real.sqrt_nonneg _)).trans ?_
    dsimp [Q]
    have H : 5*(13*Dk*D*Real.exp (2*η))≤C0+65*Dk*D*Real.exp (2*η) := by linarith
    calc
      _ = (5*(13*Dk*D*Real.exp (2*η))/N^2)*Real.sqrt (1/X N i)*Real.exp (-η*t N i) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨e,he,hen⟩:=HQ N D Q hN hD hQ.le (Ktail 0 α hα n) A B x y d v hy hybound HB' hB' hrow hquad
  exact ⟨x,e,hx,he,hen⟩



theorem inverse_square_threshold_crit (α η Dz Du : ℝ)  (hα : 1/2≤α) (hη : 0<η) (hη' : η<1/2)
    (hDz : 0≤Dz) (hDu : 0≤Du) : ∃ C>0,∀ᶠ n:ℕ in atTop,∀ (u z z1 z2 : ℝ→ℝ)
    (U : ∀ t≥0,|u t|≤Du*Real.exp (-η*t))
    (Z : ∀ t≥0,|z t|≤Dz*Real.exp (-η*t) ∧ |z1 t|≤Dz*Real.exp (-η*t) ∧ |z2 t|≤Dz*Real.exp (-η*t))
    (Hz : ∀ t≥0,HasDerivWithinAt z (z1 t) (Ici 0) t)
    (Hz1 : ∀ t≥0,HasDerivWithinAt z1 (z2 t) (Ici 0) t)
    (HKu : ∀ t≥0,KuPoint 0 z t=u t),
    ∃ x y e:Seq,
      (∀ i,x i=sample (anchor α n) z i) ∧ (∀ i,y i=sample (anchor α n) u i) ∧
      (∀ i,e i=(1+t (anchor α n) i)^2*(Ring.inverse (Ktail 0 α hα n) y i-x i)) ∧
      ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨Q,hQ,HQ⟩:=forward_square_threshold_crit α η Dz hα hη hη' hDz
  obtain ⟨M,hM,HM⟩:=actual_square_inverse_crit α hα
  refine ⟨M*Q,by positivity,?_⟩
  filter_upwards [HQ,eventually_ge_atTop (2:ℕ)] with n Hn hn
  intro u z z1 z2 U Z Hz Hz1 HKu
  let N:=anchor α n
  have hN : 1≤N := by
    dsimp [N,anchor,HilbertActualWaveError.X]
    have H : (2:ℝ)≤n := by exact_mod_cast hn
    linarith
  have hp : 0<N := by linarith
  let w:=fun i:ℕ=>(1+t N i)^2
  have hw : ∀ i,1≤w i := fun i=>by dsimp [w];nlinarith [node_nonneg N hp i]
  obtain ⟨x,e,hx,he,hen⟩:=Hn z z1 z2 Z Hz Hz1
  obtain ⟨y,yw,hy,hyw,hyb⟩:=square_actual_sampling η Du hη hDu u U N hN
  obtain ⟨HK,B,hB,HB⟩:=HM n hN
  have he' (i:ℕ) : e i=w i*(Ktail 0 α hα n x i-y i) := by
    rw [he,hy]
    unfold sample
    rw [HKu _ (node_nonneg N hp i)]
  obtain ⟨e',hee',hen'⟩:=inverse_norm_bound (Ktail 0 α hα n) B HK w hw x y e HB he' M Q N hM.le hQ.le hp hB hen
  exact ⟨x,y,e',hx,hy,hee',hen'⟩


#print axioms forward_square_threshold_crit
#print axioms inverse_square_threshold_crit
end HilbertCriticalSquareForwardInverse
