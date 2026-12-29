import HilbertActualQuadrature
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertForwardThreshold
open HilbertActualQuadrature HilbertActualTailOperator HilbertWeightedQuadrature HilbertTailFinal HilbertKernelRegularity HilbertKernelCellBounds HilbertKernelMidpointSum HilbertLogCellPartition HilbertSamplingNorm HilbertOperatorRow
set_option maxHeartbeats 1000000
theorem forward_threshold (a α η D : ℝ) (ha : 0<a) (hα : 1/2≤α) (hη : 0<η) (hη' : η<1/2) (hD : 0≤D)
    : ∃ C>0,∀ᶠ n:ℕ in atTop,∀ (u u1 u2 : ℝ→ℝ)
    (U : ∀ z≥0,|u z|≤D*Real.exp (-η*z) ∧ |u1 z|≤D*Real.exp (-η*z) ∧ |u2 z|≤D*Real.exp (-η*z))
    (Hu : ∀ z≥0,HasDerivWithinAt u (u1 z) (Ici 0) z)
    (Hu1 : ∀ z≥0,HasDerivWithinAt u1 (u2 z) (Ici 0) z),
    ∃ x e : Seq,
      (∀ j,x j=sample (anchor α n) u j) ∧
      (∀ i,e i=(1+t (anchor α n) i)*(Ktail a α hα n x i-sample (anchor α n) (KuPoint a u) i)) ∧ ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨Dk,hDk,K⟩:=common_plus_bounds a η hη hη'
  obtain ⟨C0,hC0,HC⟩:=tail_lemma a α ha hα
  obtain ⟨C1,hC1,HQ⟩:=weighted_quad η hη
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
  obtain ⟨A,B,hA,hB,hd,hcol,HA,HB⟩:=Hn
  have HB' (i j:ℕ) : B (lp.single 2 j 1) i=((1+t N i)/(1+t N j))*A (lp.single 2 j 1) i := by
    rw [HA i j,HB i j,sample_weight α n i hN,sample_weight α n j hN]
  obtain ⟨x,y,hx,hy,hybound⟩:=actual_sampling η D hη hD u (fun z hz=>(U z hz).1) N hN
  let v:=sample N (KuPoint a u)
  let d:=fun i:ℕ=>x i+Real.sqrt (1/X N i)*(∑' j:ℕ,kernel a (t N i-t N j)*u (t N j)/X N j)
  have Hq (i:ℕ) := quad_sum a η Dk D ha hη hDk.le hD K u u1 u2 U Hu Hu1 N hN i
  have hrow (i:ℕ) : Ktail a α hα n x i-A x i=d i := residual_row a α hα n i hN u x hx A HA (Hq i).1
  have hB' : ‖B‖≤Q/N^2 := hB.trans (div_le_div_of_nonneg_right (by dsimp [Q];exact le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  have hquad (i:ℕ) : |d i-v i|≤Q/N^2*Real.sqrt (1/X N i)*Real.exp (-η*t N i) := by
    dsimp [d,v,KuPoint,sample]
    rw [hx i]
    unfold sample
    rw [show Real.sqrt (1/X N i)*u (t N i)+Real.sqrt (1/X N i)*(∑' j:ℕ,kernel a (t N i-t N j)*u (t N j)/X N j)-
      Real.sqrt (1/X N i)*(u (t N i)+∫ z in Ioi (0:ℝ),kernel a (t N i-z)*u z)=
      Real.sqrt (1/X N i)*((∑' j:ℕ,kernel a (t N i-t N j)*u (t N j)/X N j)-
       ∫ z in Ioi (0:ℝ),kernel a (t N i-z)*u z) by ring]
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (Hq i).2 (Real.sqrt_nonneg _)).trans ?_
    dsimp [Q]
    have H : 5*(13*Dk*D*Real.exp (2*η))≤C0+65*Dk*D*Real.exp (2*η) := by linarith
    calc
      _ = (5*(13*Dk*D*Real.exp (2*η))/N^2)*Real.sqrt (1/X N i)*Real.exp (-η*t N i) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨e,he,hen⟩:=HQ N D Q hN hD hQ.le (Ktail a α hα n) A B x y d v hy hybound HB' hB' hrow hquad
  exact ⟨x,e,hx,he,hen⟩


#print axioms forward_threshold
end HilbertForwardThreshold
