import CenteredGreenErrorOperator
import HilbertTailSchurEstimate
import HilbertRetainedTail
open Filter Set
open scoped Topology ENNReal
namespace HilbertGreenTailOps
open CenteredGreenErrorOperator CenteredGreenWeightedColumn CenteredGreenErrorRow
  HilbertTailSchurEstimate HilbertActualWaveError HilbertRetainedTail HilbertSchurTest
set_option maxHeartbeats 1000000

theorem weight_ident (α : ℝ) (n i : ℕ) (hb : 0<X α n-1/2) (hX : 0<X α n+(i:ℝ)) :
    CenteredGreenWeighted.weight (CenteredGreenTail.X α n-1/2) (CenteredGreenTail.X α (n+i)) =
    weight (X α n) (X α n-1/2) i := by
  change CenteredGreenWeighted.weight (X α n-1/2) (X α (n+i))=_
  rw [X_add]
  unfold CenteredGreenWeighted.weight weight
  rw [Real.log_div hX.ne' hb.ne']
  ring

theorem green_tail_ops (α : ℝ) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      |error α hα n n|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=error α hα (n+i) (n+j)) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) (X α n-1/2) i/weight (X α n) (X α n-1/2) j)*error α hα (n+i) (n+j)) := by
  obtain ⟨J,HJ⟩:=centered_error_ops α hα
  obtain ⟨L,HL⟩:=weighted_column α hα
  let d := |CenteredGreenTail.δ α|
  let C := 1+128*d
  have hC : 0<C := by dsimp [C,d];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop L,eventually_ge_atTop (1:ℕ)] with n hnJ hnL hn
  let N := X α n
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hNn : (n:ℝ)≤N := by dsimp [N,X];linarith
  have hN : 1≤N := hnR.trans hNn
  have hb : 0<N-1/2 := by linarith
  obtain ⟨A,B,hA,hB,HA,HB⟩:=HJ n hnJ
  have Hd := (HL n hnL).1
  have Hcol := (HL n hnL).2.2
  have HC1 : 64*d/N^2≤C/(n:ℝ)^2 := by
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)) hNn 2)).trans
      (div_le_div_of_nonneg_right (by dsimp [C];linarith [abs_nonneg (CenteredGreenTail.δ α)]) (by positivity))
  have HC2 : 16*d/N^3≤C*omega N 0/(n:ℝ)^2 := by
    unfold omega
    simp only [Nat.cast_zero,add_zero]
    rw [show 16*d/N^3=(16*d/N)/(N^2) by ring]
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)) hNn 2)).trans
      (div_le_div_of_nonneg_right (by dsimp [C];rw [mul_one_div];apply div_le_div_of_nonneg_right (by linarith [abs_nonneg (CenteredGreenTail.δ α)]) (by linarith)) (by positivity))
  have Hweight (i:ℕ) : CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+i))=weight N (N-1/2) i :=
    weight_ident α n i hb (by positivity)
  have HB' (i j:ℕ) : B (lp.single 2 j 1) i=(weight N (N-1/2) i/weight N (N-1/2) j)*error α hα (n+i) (n+j) := by
    rw [HB]
    change (CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+i))/CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+j)))*error α hα (n+i) (n+j)=_
    rw [Hweight i,Hweight j]
  have hω : sw N 0^2=1/N := by rw [sw_sq _ (by linarith)];simp [omega]
  have HcolBound : ‖B (lp.single 2 0 1)‖≤128*d*sw N 0/N^2 := by
    let x := B (lp.single 2 0 1)
    have Hsq : HasSum (fun i:ℕ=>(x i)^2) (‖x‖^2) := by
      simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using
        lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x
    have hws := weight_ge_one N (N-1/2) hb (by linarith) 0
    have Hpoint (i:ℕ) : (x i)^2≤(CenteredGreenWeighted.weight (N-1/2) (CenteredGreenTail.X α (n+i))*
      error α hα (n+i) n)^2 := by
      dsimp [x]
      rw [HB',Hweight, Nat.add_zero] -- Hweight rewriting direction must target RHS; check
      have H1 : 0<weight N (N-1/2) 0 := by linarith
      rw [div_mul_eq_mul_div,div_pow]
      apply div_le_self (sq_nonneg _) (by nlinarith)
    have Hsum := Hsq.summable.tsum_le_tsum Hpoint (HL n hnL).2.1
    rw [Hsq.tsum_eq] at Hsum
    have Hnorm : ‖x‖^2≤8192*d^2/N^5 := Hsum.trans Hcol
    have E : (128*d*sw N 0/N^2)^2=16384*d^2/N^5 := by
      rw [div_pow,mul_pow,mul_pow,hω]
      field_simp
      <;> ring
    have Hpos : 0≤128*d*sw N 0/N^2 := div_nonneg (mul_nonneg (by dsimp [d];positivity) (sw_pos N (by linarith) 0).le) (sq_nonneg _)
    change ‖x‖≤_
    apply le_of_pow_le_pow_left₀ (n:=2) (by norm_num) Hpos
    rw [E]
    exact Hnorm.trans (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg d]) (by positivity))
  refine ⟨A,B,hA.trans HC1,hB.trans HC1,Hd.trans HC2,?_,HA,HB'⟩
  exact HcolBound.trans ((div_le_div_of_nonneg_left (mul_nonneg (by dsimp [d];positivity) (sw_pos N (by linarith) 0).le)
    (by positivity : 0<(n:ℝ)^2) (pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)) hNn 2)).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C];linarith) (sw_pos _ (by linarith) _).le) (by positivity)))

#print axioms green_tail_ops
end HilbertGreenTailOps
