import HilbertActualTailOperator
import HilbertWeightedQuadrature
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertActualQuadrature
open HilbertActualTailOperator HilbertWeightedQuadrature HilbertTailFinal HilbertKernelRegularity HilbertKernelCellBounds HilbertKernelMidpointSum HilbertLogCellPartition HilbertSamplingNorm HilbertOperatorRow
set_option maxHeartbeats 1000000

noncomputable def sample (N : ℝ) (u : ℝ→ℝ) (j : ℕ) := Real.sqrt (1/X N j)*u (t N j)
noncomputable def KuPoint (a : ℝ) (u : ℝ→ℝ) (t : ℝ) :=
  u t+∫ z in Ioi (0:ℝ),kernel a (t-z)*u z

theorem actual_sampling (η D : ℝ) (hη : 0<η) (hD : 0≤D) (u : ℝ→ℝ)
    (U : ∀ z≥0,|u z|≤D*Real.exp (-η*z)) :
    ∀ N≥1,∃ x y : Seq,(∀ j,x j=sample N u j) ∧ (∀ j,y j=(1+t N j)*x j) ∧
      (∀ j,|y j|≤D*Real.sqrt (1/X N j)*(1+t N j)*Real.exp (-η*t N j)) := by
  obtain ⟨C,hC,H⟩:=sampling_norm η hη
  intro N hN
  have hp : 0<N := by linarith
  have hX (j:ℕ) : 0<X N j := by unfold X;positivity
  have B (j:ℕ) : |sample N u j|≤D*Real.sqrt (1/X N j)*Real.exp (-η*t N j) := by
    unfold sample
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (U _ (node_nonneg N hp j)) (Real.sqrt_nonneg _)).trans_eq (by ring)
  obtain ⟨x,hx,hxn⟩:=H N D hN hD (sample N u) (fun j=>by
    refine (B j).trans ?_
    have ht := node_nonneg N hp j
    calc
      _ = D*Real.sqrt (1/X N j)*1*Real.exp (-η*t N j) := by ring
      _ ≤ _ := by gcongr;linarith)
  have Y (j:ℕ) : |(1+t N j)*x j|≤D*Real.sqrt (1/X N j)*(1+t N j)*Real.exp (-η*t N j) := by
    have ht := node_nonneg N hp j
    rw [abs_mul,abs_of_nonneg (by linarith),hx]
    exact (mul_le_mul_of_nonneg_left (B j) (by linarith)).trans_eq (by ring)
  obtain ⟨y,hy,hyn⟩:=H N D hN hD (fun j=>(1+t N j)*x j) Y
  exact ⟨x,y,hx,hy,fun j=>by rw [hy];exact Y j⟩

theorem residual_row (a α : ℝ) (hα : 1/2≤α) (n i : ℕ) (hN : 1≤anchor α n)
    (u : ℝ→ℝ) (x : Seq) (hx : ∀ j,x j=sample (anchor α n) u j)
    (A : Seq→L[ℝ] Seq) (HA : ∀ i j,A (lp.single 2 j 1) i=Eentry a α hα n i j)
    (HS : Summable (fun j:ℕ=>kernel a (t (anchor α n) i-t (anchor α n) j)*u (t (anchor α n) j)/X (anchor α n) j)) :
    Ktail a α hα n x i-A x i=x i+Real.sqrt (1/X (anchor α n) i)*
       ∑' j:ℕ,kernel a (t (anchor α n) i-t (anchor α n) j)*u (t (anchor α n) j)/X (anchor α n) j := by
  let N:=anchor α n
  have hp : 0<N := by dsimp [N];linarith
  have hxpos (j:ℕ) : 0<X N j := by unfold X;positivity
  have H1 := row_hasSum (Ktail a α hα n) x i
  have H2 := row_hasSum A x i
  have H3 := H1.sub H2
  have Hδ : HasSum (fun j:ℕ=>if i=j then x i else 0) (x i) := by
    classical
    simpa [eq_comm] using (hasSum_ite_eq i (x i))
  have H := Hδ.add (HS.hasSum.mul_left (Real.sqrt (1/X N i)))
  apply H3.unique
  convert H using 1
  funext j
  rw [HA,Eentry_sample a α hα n i j hN,hx j]
  simp only [sample]
  have E : Real.sqrt (1/X N j)^2=1/X N j := Real.sq_sqrt (div_nonneg (by norm_num) (hxpos j).le)
  by_cases h:i=j
  · subst j
    simp only [if_true,if_pos rfl,sub_self,one_mul,hx,sample]
    dsimp [N] at E ⊢
    linear_combination (Real.sqrt (1/X (anchor α n) i)*kernel a 0*u (t (anchor α n) i))*E
  · simp only [if_neg h,zero_add,sub_zero]
    linear_combination (Real.sqrt (1/X N i)*kernel a (t N i-t N j)*u (t N j))*E

theorem forward_quadrature (a α η D : ℝ) (ha : 0<a) (hα : 1/2≤α) (hη : 0<η) (hη' : η<1/2) (hD : 0≤D)
    (u u1 u2 : ℝ→ℝ)
    (U : ∀ z≥0,|u z|≤D*Real.exp (-η*z) ∧ |u1 z|≤D*Real.exp (-η*z) ∧ |u2 z|≤D*Real.exp (-η*z))
    (Hu : ∀ z≥0,HasDerivWithinAt u (u1 z) (Ici 0) z)
    (Hu1 : ∀ z≥0,HasDerivWithinAt u1 (u2 z) (Ici 0) z) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∃ x e : Seq,
      (∀ j,x j=sample (anchor α n) u j) ∧
      (∀ i,e i=(1+t (anchor α n) i)*(Ktail a α hα n x i-sample (anchor α n) (KuPoint a u) i)) ∧ ‖e‖≤C/(anchor α n)^2 := by
  obtain ⟨Dk,hDk,K⟩:=common_plus_bounds a η hη hη'
  obtain ⟨C0,hC0,HC⟩:=tail_lemma a α ha hα
  obtain ⟨C1,hC1,HQ⟩:=weighted_quad η hη
  let Q:=C0+65*Dk*D*Real.exp (2*η)
  have hQ : 0<Q := by dsimp [Q];positivity
  refine ⟨C1*Q*(D+1),by positivity,?_⟩
  filter_upwards [HC,eventually_ge_atTop (2:ℕ)] with n Hn hn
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

#print axioms forward_quadrature
end HilbertActualQuadrature
