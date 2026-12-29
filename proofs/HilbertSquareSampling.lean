import HilbertActualQuadrature
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertSquareSampling
open HilbertLogCellPartition HilbertSamplingNorm HilbertOperatorRow HilbertActualQuadrature
set_option maxHeartbeats 1500000

theorem linear_decay_absorb (η t:ℝ) (hη:0<η) (ht:0≤t) :
    (1+t)*Real.exp (-η*t)≤(1+2/η)*Real.exp (-(η/2)*t) := by
  have H:=Real.add_one_le_exp (η/2*t)
  have HE:1+t≤(1+2/η)*Real.exp (η/2*t) := by
    have H' : t≤(2/η)*Real.exp (η/2*t) := by
      have HH:=mul_le_mul_of_nonneg_left (show η/2*t≤Real.exp (η/2*t) by linarith) (show 0≤2/η by positivity)
      have E:(2/η)*(η/2*t)=t:=by field_simp [hη.ne']
      rw [E] at HH
      exact HH
    have H1:1≤Real.exp (η/2*t):=Real.one_le_exp_iff.mpr (by positivity)
    rw [add_mul,one_mul]
    linarith
  refine (mul_le_mul_of_nonneg_right HE (Real.exp_nonneg _)).trans_eq ?_
  rw [mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem square_sampling_norm (η:ℝ) (hη:0<η) :
    ∃ C>0,∀ N M:ℝ,1≤N→0≤M→∀ f:ℕ→ℝ,
      (∀ j,|f j|≤M*Real.sqrt (1/X N j)*(1+t N j)^2*Real.exp (-η*t N j)) →
      ∃ y:Seq,(∀ j,y j=f j) ∧ ‖y‖≤C*M := by
  obtain ⟨C,hC,H⟩:=sampling_norm (η/2) (by linarith)
  refine ⟨C*(1+2/η),by positivity,?_⟩
  intro N M hN hM f F
  obtain ⟨y,hy,hyn⟩:=H N (M*(1+2/η)) hN (by positivity) f (fun j=>by
    have ht:=node_nonneg N (by linarith) j
    have H:=linear_decay_absorb η (t N j) hη ht
    refine (F j).trans ?_
    calc
      _ = (M*Real.sqrt (1/X N j)*(1+t N j))*((1+t N j)*Real.exp (-η*t N j)):=by ring
      _ ≤ (M*Real.sqrt (1/X N j)*(1+t N j))*((1+2/η)*Real.exp (-(η/2)*t N j)):=mul_le_mul_of_nonneg_left H (by positivity)
      _ = _:=by ring)
  exact ⟨y,hy,hyn.trans_eq (by ring)⟩

theorem square_weighted_quad (η : ℝ) (hη : 0<η) :
    ∃ C>0,∀ (N M Q : ℝ),1≤N → 0≤M → 0≤Q →
      ∀ (K A B : Seq→L[ℝ] Seq) (x y : Seq) (u v : ℕ→ℝ),
      (∀ j,y j=(1+t N j)^2*x j) →
      (∀ j,|y j|≤M*Real.sqrt (1/(X N j))*(1+t N j)^2*Real.exp (-η*t N j)) →
      (∀ i j,B (lp.single 2 j 1) i=((1+t N i)/(1+t N j))^2*A (lp.single 2 j 1) i) →
      ‖B‖≤Q/N^2 →
      (∀ i,K x i-A x i=u i) →
      (∀ i,|u i-v i|≤Q/N^2*Real.sqrt (1/(X N i))*Real.exp (-η*t N i)) →
      ∃ e : Seq, (∀ i,e i=(1+t N i)^2*(K x i-v i)) ∧ ‖e‖≤C*Q*(M+1)/N^2 := by
  obtain ⟨C,hC,H⟩:=square_sampling_norm η hη
  refine ⟨C,hC,?_⟩
  intro N M Q hN hM hQ K A B x y u v hy hybound HB hB Hu Hq
  have hp : 0<N := by linarith
  have hw (i:ℕ) : 0<(1+t N i)^2 := by
    have H:0<1+t N i:=by linarith [node_nonneg N hp i]
    exact sq_pos_of_pos H
  obtain ⟨y',hy',hynorm⟩:=H N M hN hM (fun j=>y j) hybound
  have ey : y'=y := by apply lp.ext;funext i;exact hy' i
  rw [ey] at hynorm
  obtain ⟨z,hz,hznorm⟩:=H N (Q/N^2) hN (by positivity) (fun i=>(1+t N i)^2*(u i-v i)) (by
    intro i
    rw [abs_mul,abs_of_pos (hw i)]
    exact (mul_le_mul_of_nonneg_left (Hq i) (hw i).le).trans_eq (by ring))
  let e:=B y+z
  refine ⟨e,?_,?_⟩
  · intro i
    change (B y) i+z i=_
    have HB' (i j:ℕ): B (lp.single 2 j 1) i=((1+t N i)^2/(1+t N j)^2)*A (lp.single 2 j 1) i := by rw [HB,div_pow]
    rw [weighted_action A B (fun i=>(1+t N i)^2) hw HB' x y hy i,hz,← Hu]
    ring
  · calc
      ‖e‖≤‖B y‖+‖z‖ := norm_add_le _ _
      _ ≤ ‖B‖*‖y‖+C*(Q/N^2) := add_le_add (ContinuousLinearMap.le_opNorm B y) hznorm
      _ ≤ (Q/N^2)*(C*M)+C*(Q/N^2) := add_le_add_right (mul_le_mul hB hynorm (norm_nonneg _) (by positivity)) _
      _ = _ := by ring


theorem square_actual_sampling (η D : ℝ) (hη : 0<η) (hD : 0≤D) (u : ℝ→ℝ)
    (U : ∀ z≥0,|u z|≤D*Real.exp (-η*z)) :
    ∀ N≥1,∃ x y : Seq,(∀ j,x j=sample N u j) ∧ (∀ j,y j=(1+t N j)^2*x j) ∧
      (∀ j,|y j|≤D*Real.sqrt (1/X N j)*(1+t N j)^2*Real.exp (-η*t N j)) := by
  obtain ⟨C,hC,H⟩:=square_sampling_norm η hη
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
      _ ≤ _ := by gcongr; nlinarith)
  have Y (j:ℕ) : |(1+t N j)^2*x j|≤D*Real.sqrt (1/X N j)*(1+t N j)^2*Real.exp (-η*t N j) := by
    have ht := node_nonneg N hp j
    rw [abs_mul,abs_of_nonneg (sq_nonneg _),hx]
    exact (mul_le_mul_of_nonneg_left (B j) (by positivity)).trans_eq (by ring)
  obtain ⟨y,hy,hyn⟩:=H N D hN hD (fun j=>(1+t N j)^2*x j) Y
  exact ⟨x,y,hx,hy,fun j=>by rw [hy];exact Y j⟩


#print axioms square_weighted_quad
#print axioms square_actual_sampling
#print axioms linear_decay_absorb
#print axioms square_sampling_norm
end HilbertSquareSampling
