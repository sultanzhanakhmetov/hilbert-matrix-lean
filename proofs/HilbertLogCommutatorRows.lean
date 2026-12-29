import HilbertLogCommutatorSums
open Filter Set Finset MeasureTheory
open scoped Topology
namespace HilbertLogCommutatorRows
open HilbertLogCommutatorScalar HilbertLogCommutatorSums CenteredGreenTail LogEmbeddingScalar
set_option maxHeartbeats 1000000

noncomputable def envelope (b : ℝ) (j l : ℕ) : ℝ :=
  if l<j then (b+(j:ℝ))^(-1/4:ℝ)*(b+(l:ℝ))^(-3/4:ℝ)
  else (b+(j:ℝ))^(1/4:ℝ)*(b+(l:ℝ))^(-5/4:ℝ)

theorem envelope_nonneg (b : ℝ) (hb : 0<b) (j l : ℕ) : 0≤envelope b j l := by
  unfold envelope
  split_ifs <;> positivity

theorem envelope_sum (b : ℝ) (hb : 0<b) (j : ℕ) :
    Summable (envelope b j) ∧ (∑' l, envelope b j l)≤2/b+8 := by
  let x := b+(j:ℝ)
  have hx : 0<x := by dsimp [x]; positivity
  have hxb : b≤x := by dsimp [x]; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have Htail := rpow_tail_sum_bound x hx
  have E (k : ℕ) : envelope b j (k+j)=x^(1/4:ℝ)*(x+(k:ℝ))^(-5/4:ℝ) := by
    unfold envelope
    rw [if_neg (by omega)]
    dsimp [x]
    push_cast
    rw [show b+(↑k+↑j)=b+↑j+↑k by ring]
  have Hs : Summable (fun k => envelope b j (k+j)) := by
    simp_rw [E]
    exact Htail.1.mul_left _
  have HS : Summable (envelope b j) := (summable_nat_add_iff j).1 Hs
  refine ⟨HS,?_⟩
  rw [← HS.sum_add_tsum_nat_add j]
  have Hpre : ∑ l∈range j,envelope b j l≤1/b+4 := by
    have H := rpow_prefix_bound b hb j
    have H' : (∑ l∈range j,(b+(l:ℝ))^(-3/4:ℝ))≤b^(-3/4:ℝ)+4*(x^(1/4:ℝ)-b^(1/4:ℝ)) := by
      calc
        _ ≤ ∑ l∈range (j+1),(b+(l:ℝ))^(-3/4:ℝ) := by
          rw [sum_range_succ]
          exact le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _)
        _ ≤ _ := H
    have EP : (∑ l∈range j,envelope b j l)=x^(-1/4:ℝ)*∑ l∈range j,(b+(l:ℝ))^(-3/4:ℝ) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro l hl
      rw [envelope,if_pos (mem_range.1 hl)]
    rw [EP]
    have HH := mul_le_mul_of_nonneg_left H' (Real.rpow_nonneg hx.le (-1/4))
    have Hpow : x^(-1/4:ℝ)≤b^(-1/4:ℝ) := Real.rpow_le_rpow_of_nonpos hb hxb (by norm_num)
    have Hprod := mul_le_mul_of_nonneg_right Hpow (Real.rpow_nonneg hb.le (-3/4))
    rw [← Real.rpow_add hb,show (-1/4:ℝ)+(-3/4)=-1 by norm_num,Real.rpow_neg_one,← one_div] at Hprod
    have Hunit : x^(-1/4:ℝ)*x^(1/4:ℝ)=1 := by rw [← Real.rpow_add hx];norm_num
    nlinarith [mul_nonneg (Real.rpow_nonneg hx.le (-1/4)) (Real.rpow_nonneg hb.le (1/4))]
  have Hpost : (∑' k : ℕ,envelope b j (k+j))≤1/b+4 := by
    simp_rw [E,tsum_mul_left]
    have HH := mul_le_mul_of_nonneg_left Htail.2 (Real.rpow_nonneg hx.le (1/4))
    have Hunit : x^(1/4:ℝ)*x^(-1/4:ℝ)=1 := by rw [← Real.rpow_add hx];norm_num
    have Hinv : x^(1/4:ℝ)*x^(-5/4:ℝ)=1/x := by rw [← Real.rpow_add hx,show (1/4:ℝ)+(-5/4)=-1 by norm_num,Real.rpow_neg_one,one_div]
    nlinarith [one_div_le_one_div_of_le hb hxb]
  calc
    _ ≤ (1/b+4)+(1/b+4) := add_le_add Hpre Hpost
    _ = _ := by ring

noncomputable def logEntry (α : ℝ) (j l : ℕ) : ℝ :=
  (Real.log (X α j)-Real.log (X α l))*G α (max j l)

noncomputable def normalized (α : ℝ) (j l : ℕ) : ℝ :=
  |logEntry α j l| *(Real.sqrt (X α j)/Real.sqrt (X α l))

theorem normalized_bound (α : ℝ) (ha : 1/2≤α) (C : ℝ) (hC : 0<C)
    (hG : ∀ j, G α j≤C/X α j) (j l : ℕ) :
    normalized α j l≤(4*C)*envelope (α/2) j l := by
  have hb : 0<α/2 := by linarith
  have hx : 0<X α j := by unfold X; positivity
  have hy : 0<X α l := by unfold X; positivity
  unfold normalized logEntry
  rw [abs_mul,abs_of_nonneg (G_nonneg α ha _)]
  by_cases hjl : l<j
  · rw [max_eq_left hjl.le]
    have H : X α l≤X α j := by unfold X; exact add_le_add_right (by exact_mod_cast hjl.le) _
    have E := normalized_envelope_left (X α j) (X α l) hx hy H
    have H' := mul_le_mul_of_nonneg_left (hG j) (abs_nonneg (Real.log (X α j)-Real.log (X α l)))
    have HH := mul_le_mul_of_nonneg_right H' (by positivity : 0≤Real.sqrt (X α j)/Real.sqrt (X α l))
    calc
      _ ≤ _ := HH
      _ = C*(|Real.log (X α j)-Real.log (X α l)| *(1/X α j)*(Real.sqrt (X α j)/Real.sqrt (X α l))) := by ring
      _ ≤ C*(4*(X α j)^(-1/4:ℝ)*(X α l)^(-3/4:ℝ)) := mul_le_mul_of_nonneg_left E hC.le
      _ = _ := by rw [envelope,if_pos hjl]; unfold X; rw [add_comm (↑j:ℝ),add_comm (↑l:ℝ)]; ring
  · have h : j≤l := by omega
    rw [max_eq_right h]
    have H : X α j≤X α l := by unfold X; exact add_le_add_right (by exact_mod_cast h) _
    have E := normalized_envelope_right (X α j) (X α l) hx hy H
    have H' := mul_le_mul_of_nonneg_left (hG l) (abs_nonneg (Real.log (X α j)-Real.log (X α l)))
    have HH := mul_le_mul_of_nonneg_right H' (by positivity : 0≤Real.sqrt (X α j)/Real.sqrt (X α l))
    calc
      _ ≤ _ := HH
      _ = C*(|Real.log (X α j)-Real.log (X α l)| *(1/X α l)*(Real.sqrt (X α j)/Real.sqrt (X α l))) := by ring
      _ ≤ C*(4*(X α j)^(1/4:ℝ)*(X α l)^(-5/4:ℝ)) := mul_le_mul_of_nonneg_left E hC.le
      _ = _ := by rw [envelope,if_neg hjl]; unfold X; rw [add_comm (↑j:ℝ),add_comm (↑l:ℝ)]; ring

theorem row_sum (α : ℝ) (ha : 1/2≤α) :
    ∃ M : ℝ, 0<M ∧ ∀ j : ℕ, Summable (normalized α j) ∧ (∑' l,normalized α j l)≤M := by
  obtain ⟨C,hC,hG⟩ := G_global_center_bound α ha
  have hb : 0<α/2 := by linarith
  refine ⟨4*C*(2/(α/2)+8),by positivity,?_⟩
  intro j
  have H := envelope_sum (α/2) hb j
  have HS := H.1.mul_left (4*C)
  have HN := Summable.of_nonneg_of_le (fun l => by unfold normalized; positivity) (normalized_bound α ha C hC hG j) HS
  refine ⟨HN,?_⟩
  calc
    _ ≤ ∑' l,4*C*envelope (α/2) j l := HN.tsum_le_tsum (normalized_bound α ha C hC hG j) HS
    _ ≤ _ := by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left H.2 (by positivity)

#print axioms envelope_sum
#print axioms normalized_bound
#print axioms row_sum
end HilbertLogCommutatorRows
