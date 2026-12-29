import HilbertPivotPairingError
open Filter Set
open scoped Topology ENNReal InnerProductSpace
namespace HilbertPivotSampleNorm
open HilbertSamplingNorm HilbertActualQuadrature HilbertLogCellPartition HilbertOperatorRow HilbertWeightedToPlain
set_option maxHeartbeats 1000000

theorem sample_norm_bound (η:ℝ) (hη:0<η) :
    ∃ C>0,∀ (N D:ℝ),1≤N → 0≤D → ∀ (u:ℝ→ℝ) (x:Seq),
    (∀ t≥0,|u t|≤D*Real.exp (-η*t)) → (∀ j,x j=sample N u j) → ‖x‖≤C*D := by
  obtain ⟨C,hC,H⟩:=sampling_norm η hη
  refine ⟨C,hC,?_⟩
  intro N D hN hD u x hu hx
  have Hx (j:ℕ) : |x j|≤D*Real.sqrt (1/X N j)*(1+t N j)*Real.exp (-η*t N j) := by
    have ht:=node_nonneg N (by linarith) j
    rw [hx,sample,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have H0: Real.sqrt (1/X N j)*|u (t N j)|≤Real.sqrt (1/X N j)*(D*Real.exp (-η*t N j)) :=
      mul_le_mul_of_nonneg_left (hu _ ht) (Real.sqrt_nonneg _)
    refine H0.trans ?_
    calc
      _ = D*Real.sqrt (1/X N j)*1*Real.exp (-η*t N j):=by ring
      _ ≤ _ := by gcongr;linarith
  obtain ⟨y,hy,hyn⟩:=H N D hN hD (fun j=>x j) Hx
  rw [show x=y from lp.ext (funext (fun j=>(hy j).symm))]
  exact hyn

theorem inverse_error_plain (N:ℝ) (hN:1≤N) (x y e:Seq)
    (H:∀ j,e j=(1+t N j)*(y j-x j)) :
    ‖y-x‖≤‖e‖ := by
  apply plain_norm (fun j=>1+t N j) (fun j=>by have :=node_nonneg N (by linarith) j;linarith)
  intro j
  exact H j

#print axioms sample_norm_bound
#print axioms inverse_error_plain
end HilbertPivotSampleNorm
