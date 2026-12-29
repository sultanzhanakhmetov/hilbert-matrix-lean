import Hilbert18MainWaveJets
import HilbertCriticalMomentPairing
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace Hilbert18MainPairing
open Hilbert18UniformWave Hilbert18WaveScale Hilbert18MainWaveJets HilbertOscillatoryPairing HilbertSquareSampling HilbertLogCellPartition
set_option maxHeartbeats 1500000

theorem main_pairing_uniform (α A δ D:ℝ) (hα:1/2≤α) (hA:0<A) (hδ:0<δ) (hD:0≤D) :
    ∃ C>0,∀ a∈Icc 0 A,∀ (q q1 q2:ℝ→ℝ),
    (∀ t≥0,|q t|≤D*Real.exp (-δ*t) ∧ |q1 t|≤D*Real.exp (-δ*t) ∧ |q2 t|≤D*Real.exp (-δ*t)) →
    (∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t) →
    (∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t) →
    ∀ N≥1,
    let L:=Real.log N
    let s:=fun j:ℕ=>mainWave α a (L+t N j)*q (t N j)/X N j
    Summable s ∧ |(∑' j:ℕ,s j)-(∫ t in Ioi (0:ℝ),mainWave α a (L+t)*q t)|≤C*waveScale α a L/N^2 := by
  obtain ⟨K,hK,HK⟩:=wave_jets_uniform α A hα hA
  let C:=1+52*(4*K*D*(1+2/δ))
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro a ha q q1 q2 Hq Hq1 Hq2 N hN
  dsimp only
  let L:=Real.log N
  let S:=waveScale α a L
  have hL:0≤L:=Real.log_nonneg hN
  have hS:1≤S:=waveScale_ge_one α a L ha.1 hL
  have hS0:0≤S:=by linarith
  let w:=fun t:ℝ=>mainWave α a (L+t)
  let w1:=fun t:ℝ=>mainWave1 α a (L+t)
  let w2:=fun t:ℝ=>mainWave2 α a (L+t)
  let p:=fun t:ℝ=>w t*q t
  let p1:=fun t:ℝ=>w1 t*q t+w t*q1 t
  let p2:=fun t:ℝ=>w2 t*q t+2*w1 t*q1 t+w t*q2 t
  have Hw (t:ℝ):HasDerivAt w (w1 t) t := by
    convert (mainWave_hasDeriv α a (L+t)).comp t ((hasDerivAt_id t).const_add L) using 1 <;> simp [w,w1,add_comm]
  have Hw1 (t:ℝ):HasDerivAt w1 (w2 t) t := by
    convert (mainWave1_hasDeriv α a (L+t)).comp t ((hasDerivAt_id t).const_add L) using 1 <;> simp [w1,w2,add_comm]
  have Hd (t:ℝ) (ht:0≤t):HasDerivWithinAt p (p1 t) (Ici 0) t := by
    convert (Hw t).hasDerivWithinAt.mul (Hq1 t ht) using 1 <;> simp [p,p1] <;> ring
  have Hd1 (t:ℝ) (ht:0≤t):HasDerivWithinAt p1 (p2 t) (Ici 0) t := by
    convert ((Hw1 t).hasDerivWithinAt.mul (Hq1 t ht)).add ((Hw t).hasDerivWithinAt.mul (Hq2 t ht)) using 1 <;> simp [p1,p2] <;> ring
  let B:=4*K*D*S*(1+2/δ)
  have hB:0≤B:=by dsimp [B];positivity
  have HP (t:ℝ) (ht:0≤t):
      |p t|≤B*Real.exp (-(δ/2)*t) ∧ |p1 t|≤B*Real.exp (-(δ/2)*t) ∧ |p2 t|≤B*Real.exp (-(δ/2)*t) := by
    obtain ⟨H0,H1,H2⟩:=Hq t ht
    obtain ⟨W,W1,W2⟩:=HK a ha (L+t) (by linarith)
    have W0:|w t|≤K*S*(1+t):=W.trans ((mul_le_mul_of_nonneg_left (waveScale_product α a L t ha.1 hL ht) hK.le).trans_eq (by ring))
    have WK:K≤K*S*(1+t):=by
      calc
        _ ≤ K*S:=le_mul_of_one_le_right hK.le hS
        _ ≤ _:=le_mul_of_one_le_right (by positivity) (by linarith)
    have W1':|w1 t|≤K*S*(1+t):=W1.trans WK
    have W2':|w2 t|≤K*S*(1+t):=W2.trans WK
    let F:=K*S*(1+t)*(D*Real.exp (-δ*t))
    have hF:0≤F:=by dsimp [F];positivity
    have Hbound:4*F≤B*Real.exp (-(δ/2)*t) := by
      have H:=mul_le_mul_of_nonneg_left (linear_decay_absorb δ t hδ ht) (show 0≤4*K*D*S by positivity)
      exact (show 4*F=4*K*D*S*((1+t)*Real.exp (-δ*t)) by dsimp [F];ring).le.trans (H.trans_eq (by dsimp [B];ring))
    have Hp:|p t|≤F:=by dsimp [p,F];rw [abs_mul];exact mul_le_mul W0 H0 (abs_nonneg _) (by positivity)
    have Hp1:|p1 t|≤2*F:=by
      dsimp [p1]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul]
      exact (add_le_add (mul_le_mul W1' H0 (abs_nonneg _) (by positivity)) (mul_le_mul W0 H1 (abs_nonneg _) (by positivity))).trans_eq (by dsimp [F];ring)
    have Hp2:|p2 t|≤4*F:=by
      dsimp [p2]
      refine ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)).trans ?_
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ)),abs_mul]
      exact (add_le_add (add_le_add (mul_le_mul W2' H0 (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left W1' (by norm_num)) H1 (abs_nonneg _) (by positivity)))
        (mul_le_mul W0 H2 (abs_nonneg _) (by positivity))).trans_eq (by dsimp [F];ring)
    exact ⟨Hp.trans ((by linarith : F≤4*F).trans Hbound),Hp1.trans ((by linarith : 2*F≤4*F).trans Hbound),Hp2.trans Hbound⟩
  have H:=cos_pairing 0 0 (δ/2) B (by linarith) hB p p1 p2 HP Hd Hd1 N hN
  simp only [zero_mul,add_zero,Real.cos_zero,mul_one,abs_zero,zero_pow (by norm_num:2≠0)] at H
  refine ⟨H.1,?_⟩
  have HE:|∑' j:ℕ,p (t N j)/X N j - 0|=|∑' j:ℕ,p (t N j)/X N j|:=by rw [sub_zero]
  change |(∑' j:ℕ,p (t N j)/X N j)-(∫ t in Ioi (0:ℝ),p t)|≤_
  rw [abs_sub_comm]
  refine H.2.trans ?_
  dsimp [B,C]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  nlinarith

#print axioms main_pairing_uniform
end Hilbert18MainPairing
