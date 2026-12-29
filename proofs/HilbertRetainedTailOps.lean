import HilbertRetainedTail
import HilbertTailColumns
open Filter Set
open scoped Topology ENNReal
namespace HilbertRetainedTailOps
open HilbertRetainedTail HilbertActualWaveError HilbertTailSchurEstimate HilbertTailColumns HilbertSchurTest
set_option maxHeartbeats 1000000

theorem retained_ops (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤10*Real.pi*C/(n:ℝ)^2 ∧ ‖B‖≤10*Real.pi*C/(n:ℝ)^2 ∧
      |residual a α hα n 0 0|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤Real.sqrt (10*Real.pi)*C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=residual a α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) b i/weight (X α n) b j)*residual a α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_residual_bound a α ha hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn b hb hbN
  let N := X α n
  have hN : 1≤N := X_ge α hα n hn
  let c := C/(n:ℝ)^2
  have hc : 0≤c := by dsimp [c];positivity
  let F := residual a α hα n
  obtain ⟨A,B,hA,hB,HA,HB⟩:=tail_ops N b c hN hb hbN hc F Hn
  have Hd := diagonal_bound N c hN hc F Hn
  have Hcol := column_bound N b c hN hb hbN hc F B Hn HB
  refine ⟨A,B,?_,?_,?_,?_,HA,HB⟩
  · exact hA.trans_eq (by dsimp [c];ring)
  · exact hB.trans_eq (by dsimp [c];ring)
  · exact Hd.trans_eq (by dsimp [c];ring)
  · exact Hcol.trans_eq (by dsimp [c];ring)

#print axioms retained_ops
end HilbertRetainedTailOps
