import HilbertRetainedOperatorEntry
import HilbertTailSchurEstimate
open Filter Set Complex
open scoped Topology
namespace HilbertRetainedTail
open HilbertRetainedEntryBound HilbertRetainedOperatorEntry HilbertActualWaveError HilbertFourierIBP
  HilbertReflectedPole HilbertTailSchurEstimate GreenSmoothFunctional
set_option maxHeartbeats 1000000

noncomputable def kW (a t : ℝ) : ℝ := (oscFT (fun x:ℝ=>Wc a (x:ℂ)) t/(2*(Real.pi:ℂ))).re

noncomputable def residual (a α : ℝ) (hα : 1/2≤α) (n i j : ℕ) : ℝ :=
    smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i)-
      sw (X α n) i*sw (X α n) j*
        kW a (HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j)

theorem X_add (α : ℝ) (n j : ℕ) : X α (n+j)=X α n+(j:ℝ) := by
  unfold X
  push_cast
  ring

theorem X_ge (α : ℝ) (hα : 1/2≤α) (n : ℕ) (hn : 1≤n) : 1≤X α n := by
  have H : (1:ℝ)≤n := by exact_mod_cast hn
  unfold X
  linarith

theorem sqrt_inv (N : ℝ) (hN : 0<N) (j : ℕ) :
    sw N j=(Real.sqrt (N+j))⁻¹ := by
  unfold sw omega
  rw [one_div,Real.sqrt_inv]

theorem retained_residual_bound (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ i j : ℕ,
      |residual a α hα n i j|≤(C/(n:ℝ)^2)*sw (X α n) i*sw (X α n) j/
        (1+|HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j|)^5 := by
  obtain ⟨C,hC,H⟩:=retained_bound a α ha hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn i j
  let N := X α n
  have hN : 0<N := by have H0 := X_ge α hα n hn;dsimp [N] at *;linarith
  let t := HilbertLogRowSum.left N i-HilbertLogRowSum.left N j
  have HT : Real.log (X α (n+i))-Real.log (X α (n+j))=t := by unfold t HilbertLogRowSum.left N;rw [X_add,X_add]
  have HH := Hn (n+i) (Nat.le_add_right _ _) (n+j) (Nat.le_add_right _ _)
  dsimp only at HH
  rw [Ukeep_entry a α ha hα n (n+i) (n+j),HT,X_add,X_add] at HH
  have HP : |(Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i))-
      kW a t|≤‖((Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i):ℝ):ℂ)-
        oscFT (fun x:ℝ=>Wc a (x:ℂ)) t/(2*(Real.pi:ℂ))‖ := by
    convert Complex.abs_re_le_norm (((Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i):ℝ):ℂ)-
        oscFT (fun x:ℝ=>Wc a (x:ℂ)) t/(2*(Real.pi:ℂ))) using 1
    try simp [kW]
  have HHH : (1+|t|)^5*|Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i)-kW a t|≤C/(n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left HP (by positivity)).trans HH
  have hsi : 0<Real.sqrt (N+i) := Real.sqrt_pos.mpr (by positivity)
  have hsj : 0<Real.sqrt (N+j) := Real.sqrt_pos.mpr (by positivity)
  have ER : residual a α hα n i j =
      sw N i*sw N j*(Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i)-kW a t) := by
    unfold residual t
    change _ = _
    rw [sqrt_inv N hN,sqrt_inv N hN]
    -- normalize inverse factors after changing N in remaining lhs
    field_simp [hsi.ne',hsj.ne']
    ring
  rw [ER,abs_mul,abs_mul,abs_of_pos (sw_pos N hN i),abs_of_pos (sw_pos N hN j)]
  have K : |Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep a n) (lp.single 2 (n+j) 1) (n+i)-kW a t|≤(C/(n:ℝ)^2)/(1+|t|)^5 :=
    (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using HHH)
  exact (mul_le_mul_of_nonneg_left K (mul_nonneg (sw_pos N hN i).le (sw_pos N hN j).le)).trans_eq (by ring)

#print axioms retained_residual_bound
end HilbertRetainedTail
