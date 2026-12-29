import HilbertScalarCubeBound
import HilbertPivotLogBounds
open Filter Set Finset
open scoped Topology
namespace Hilbert18UniformTelescope
open HilbertScalarCubeBound HilbertPivotLogBounds HilbertTailFinal
set_option maxHeartbeats 3000000

theorem telescoping_uniform (P:Set ℝ) (f:ℝ→ℕ→ℝ) (α A:ℝ) (hA:0≤A)
    (H:∀ᶠ n:ℕ in atTop,∀ a∈P,|f a (n+1)-f a n|≤A/(anchor α n)^3) :
    ∃ n0:ℕ,∀ a∈P,∃ L:ℝ,Tendsto (f a) atTop (𝓝 L) ∧
      ∀ n≥n0,|f a n-L|≤4*A/(anchor α n)^2 := by
  have HH := H.and ((anchor_tendsto α).eventually_ge_atTop 1)
  obtain ⟨n0,H0⟩:=eventually_atTop.mp HH
  refine ⟨n0,?_⟩
  intro a ha
  let g:=f a
  have shift_anchor (n k:ℕ):anchor α (n+k)=anchor α n+k:=by
    unfold anchor HilbertActualWaveError.X
    push_cast
    ring
  have hsum (n:ℕ) (hn:n0≤n) : Summable (fun k:ℕ=>g (n+k+1)-g (n+k)) := by
    have hb:1≤anchor α n:=(H0 n hn).2
    have HS:Summable (fun k:ℕ=>A*(1/(anchor α n+k)^3)):=(inv_cube_sum_bound _ hb).1.mul_left A
    apply Summable.of_norm_bounded HS
    intro k
    rw [Real.norm_eq_abs]
    have Hk: n0≤n+k:=by omega
    have Hn: |g (n+k+1)-g (n+k)|≤A/(anchor α (n+k))^3:=(H0 _ Hk).1 a ha
    rw [shift_anchor] at Hn
    exact Hn.trans_eq (by ring)
  have Htel (n k:ℕ):
      ∑ j∈range k,(g (n+j+1)-g (n+j))=g (n+k)-g n := by
    induction k with
    | zero=>simp
    | succ k ih=>
      rw [sum_range_succ,ih,show n+(k+1)=n+k+1 by omega]
      ring
  let L:=g n0+(∑' k:ℕ,(g (n0+k+1)-g (n0+k)))
  have HL0 : Tendsto (fun k:ℕ=>g (n0+k)) atTop (𝓝 L) := by
    have HH: Tendsto (fun k:ℕ=>∑ j∈range k,(g (n0+j+1)-g (n0+j))) atTop (𝓝 (∑' k:ℕ,(g (n0+k+1)-g (n0+k)))) :=
      (hsum n0 le_rfl).hasSum.tendsto_sum_nat
    simp_rw [Htel] at HH
    have H' := (tendsto_const_nhds (x:=g n0)).add HH
    apply H'.congr
    intro k
    ring
  have HL : Tendsto g atTop (𝓝 L) := by
    rw [← tendsto_add_atTop_iff_nat n0]
    simpa only [Nat.add_comm] using HL0
  refine ⟨L,HL,?_⟩
  intro n hn
  have HS:=hsum n hn
  have Hs := HS.hasSum.tendsto_sum_nat
  simp_rw [Htel] at Hs
  have HT : Tendsto (fun k:ℕ=>g (n+k)-g n) atTop (𝓝 (L-g n)) :=
    (HL.comp (show Tendsto (fun k:ℕ=>n+k) atTop atTop by simpa only [Nat.add_comm] using tendsto_add_atTop_nat n)).sub_const _
  have HE := tendsto_nhds_unique Hs HT
  rw [abs_sub_comm,← HE]
  have hb:1≤anchor α n:=(H0 n hn).2
  have Hs' : Summable (fun k:ℕ=>A*(1/(anchor α n+k)^3)):=(inv_cube_sum_bound _ hb).1.mul_left A
  have Hnorm (k:ℕ) : ‖g (n+k+1)-g (n+k)‖≤A*(1/(anchor α n+k)^3):=by
    rw [Real.norm_eq_abs,← shift_anchor]; exact ((H0 (n+k) (by omega)).1 a ha).trans_eq (by ring)
  rw [← Real.norm_eq_abs]
  calc
    _ ≤ (∑' k:ℕ,A*(1/(anchor α n+k)^3)):=(norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun k=>norm_nonneg _) Hnorm Hs')).trans ((Summable.of_nonneg_of_le (fun k=>norm_nonneg _) Hnorm Hs').tsum_le_tsum Hnorm Hs')
    _ = A*(∑' k:ℕ,1/(anchor α n+k)^3):=tsum_mul_left
    _ ≤ A*(4/(anchor α n)^2):=mul_le_mul_of_nonneg_left (inv_cube_sum_bound _ hb).2 hA
    _ = _:=by ring


#print axioms telescoping_uniform
end Hilbert18UniformTelescope
