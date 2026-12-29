import HilbertBoundedPairing
open Filter Set MeasureTheory
open scoped Topology
namespace HilbertOscillatoryPairing
open HilbertBoundedPairing HilbertLogCellPartition
set_option maxHeartbeats 1000000

theorem cos_pairing (a b η D:ℝ) (hη:0<η) (hD:0≤D)
    (q q1 q2:ℝ→ℝ)
    (Hq:∀ t≥0,|q t|≤D*Real.exp (-η*t) ∧ |q1 t|≤D*Real.exp (-η*t) ∧ |q2 t|≤D*Real.exp (-η*t))
    (Hq1:∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t)
    (Hq2:∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t)
    (N:ℝ) (hN:1≤N) :
    Summable (fun j:ℕ=>q (t N j)*Real.cos (a*t N j+b)/X N j) ∧
      |(∫ z in Ioi (0:ℝ),q z*Real.cos (a*z+b))-∑' j:ℕ,q (t N j)*Real.cos (a*t N j+b)/X N j|≤52*D*(1+|a|+a^2)/N^2 := by
  let v:=fun t:ℝ=>Real.cos (a*t+b)
  let v1:=fun t:ℝ=> -a*Real.sin (a*t+b)
  let v2:=fun t:ℝ=> -a^2*Real.cos (a*t+b)
  have Hb (t:ℝ) (ht:0≤t):|v t|≤1+|a|+a^2 ∧ |v1 t|≤1+|a|+a^2 ∧ |v2 t|≤1+|a|+a^2 := by
    dsimp [v,v1,v2]
    refine ⟨(Real.abs_cos_le_one _).trans (by nlinarith [abs_nonneg a,sq_nonneg a]),?_,?_⟩
    · rw [abs_mul,abs_neg];have H:=mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (a*t+b)) (abs_nonneg a);exact H.trans (by rw [mul_one];nlinarith [abs_nonneg a,sq_nonneg a])
    · rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg _)];have H:=mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (a*t+b)) (sq_nonneg a);exact H.trans (by rw [mul_one];nlinarith [abs_nonneg a,sq_nonneg a])
  have Hd (t:ℝ) : HasDerivAt v (v1 t) t := by
    convert (Real.hasDerivAt_cos (a*t+b)).comp t (((hasDerivAt_id t).const_mul a).add_const b) using 1 <;> simp [v,v1] <;> ring
  have Hd1 (t:ℝ) : HasDerivAt v1 (v2 t) t := by
    convert ((Real.hasDerivAt_sin (a*t+b)).comp t (((hasDerivAt_id t).const_mul a).add_const b)).const_mul (-a) using 1 <;> simp [v1,v2] <;> ring
  exact bounded_pairing η D (1+|a|+a^2) hη hD (by positivity) q q1 q2 v v1 v2 Hq Hb Hq1 Hq2 (fun t _=>(Hd t).hasDerivWithinAt) (fun t _=>(Hd1 t).hasDerivWithinAt) N hN

#print axioms cos_pairing
end HilbertOscillatoryPairing
