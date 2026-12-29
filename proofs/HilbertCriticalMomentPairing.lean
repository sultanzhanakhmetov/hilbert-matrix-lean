import HilbertOscillatoryPairing
import HilbertSquareSampling
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertCriticalMomentPairing
open HilbertOscillatoryPairing HilbertSquareSampling HilbertLogCellPartition
set_option maxHeartbeats 1500000

theorem moment_pairing (δ D:ℝ) (hδ:0<δ) (hD:0≤D) (q q1 q2:ℝ→ℝ)
    (Hq:∀ t≥0,|q t|≤D*Real.exp (-δ*t) ∧ |q1 t|≤D*Real.exp (-δ*t) ∧ |q2 t|≤D*Real.exp (-δ*t))
    (Hq1:∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t)
    (Hq2:∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t)
    (N:ℝ) (hN:1≤N) :
    Summable (fun j:ℕ=>t N j*q (t N j)/X N j) ∧
      |(∫ z in Ioi (0:ℝ),z*q z)-∑' j:ℕ,t N j*q (t N j)/X N j|≤52*(3*D*(1+2/δ))/N^2 := by
  let p:=fun t:ℝ=>t*q t
  let p1:=fun t:ℝ=>q t+t*q1 t
  let p2:=fun t:ℝ=>2*q1 t+t*q2 t
  have Hd (t:ℝ) (ht:0≤t):HasDerivWithinAt p (p1 t) (Ici 0) t := by
    convert (hasDerivWithinAt_id t (Ici 0)).mul (Hq1 t ht) using 1
    simp [p1] <;> ring
  have Hd1 (t:ℝ) (ht:0≤t):HasDerivWithinAt p1 (p2 t) (Ici 0) t := by
    convert (Hq1 t ht).add ((hasDerivWithinAt_id t (Ici 0)).mul (Hq2 t ht)) using 1
    simp [p2] <;> ring
  have HB (t:ℝ) (ht:0≤t):|p t|≤(3*D*(1+2/δ))*Real.exp (-(δ/2)*t) ∧
      |p1 t|≤(3*D*(1+2/δ))*Real.exp (-(δ/2)*t) ∧
      |p2 t|≤(3*D*(1+2/δ))*Real.exp (-(δ/2)*t) := by
    obtain ⟨H0,H1,H2⟩:=Hq t ht
    have H:=mul_le_mul_of_nonneg_left (linear_decay_absorb δ t hδ ht) (show 0≤3*D by positivity)
    have E : 3*D*((1+t)*Real.exp (-δ*t))=3*(1+t)*(D*Real.exp (-δ*t)):=by ring
    rw [E] at H
    have Hp:0≤D*Real.exp (-δ*t):=by positivity
    refine ⟨?_,?_,?_⟩
    · dsimp [p];rw [abs_mul,abs_of_nonneg ht]
      exact (mul_le_mul_of_nonneg_left H0 ht).trans ((mul_le_mul_of_nonneg_right (by linarith) Hp).trans (H.trans_eq (by ring)))
    · dsimp [p1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_of_nonneg ht]
      exact (add_le_add H0 (mul_le_mul_of_nonneg_left H1 ht)).trans (by
        calc
          _ = (1+t)*(D*Real.exp (-δ*t)):=by ring
          _ ≤ 3*(1+t)*(D*Real.exp (-δ*t)):=mul_le_mul_of_nonneg_right (by linarith) Hp
          _ ≤ _ :=H.trans_eq (by ring))
    · dsimp [p2]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_of_nonneg ht]
      exact (add_le_add (mul_le_mul_of_nonneg_left H1 (by norm_num)) (mul_le_mul_of_nonneg_left H2 ht)).trans (by
        calc
          _ = (2+t)*(D*Real.exp (-δ*t)):=by ring
          _ ≤ 3*(1+t)*(D*Real.exp (-δ*t)):=mul_le_mul_of_nonneg_right (by linarith) Hp
          _ ≤ _ :=H.trans_eq (by ring))
  have H:=cos_pairing 0 0 (δ/2) (3*D*(1+2/δ)) (by linarith) (by positivity) p p1 p2 HB Hd Hd1 N hN
  simpa [p] using H

#print axioms moment_pairing
end HilbertCriticalMomentPairing
