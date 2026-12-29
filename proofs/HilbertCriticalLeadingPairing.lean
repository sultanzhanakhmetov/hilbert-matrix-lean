import HilbertCriticalMomentPairing
import HilbertCriticalGeneralEvalError
open Filter Set MeasureTheory
open scoped Topology ENNReal
namespace HilbertCriticalLeadingPairing
open HilbertCriticalMomentPairing HilbertOscillatoryPairing HilbertCriticalRegularAmplitude HilbertCriticalGeneralWave HilbertLogCellPartition
set_option maxHeartbeats 1500000

theorem leading_pairing (α δ D:ℝ) (hδ:0<δ) (hD:0≤D)
    (q q1 q2:ℝ→ℝ)
    (Hq:∀ t≥0,|q t|≤D*Real.exp (-δ*t) ∧ |q1 t|≤D*Real.exp (-δ*t) ∧ |q2 t|≤D*Real.exp (-δ*t))
    (Hq1:∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t)
    (Hq2:∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t) :
    ∃ C>0,∀ N:ℝ,1≤N→
    let l:=fun j:ℕ=>G α*(Real.log (X N j)+κ α)*q (t N j)/X N j
    Summable l ∧
      |(∑' j:ℕ,l j)-G α*((Real.log N+κ α)*(∫ t in Ioi (0:ℝ),q t)+(∫ t in Ioi (0:ℝ),t*q t))|≤C*(1+Real.log N)/N^2 := by
  refine ⟨1+|G α| *(52*D*(1+|κ α|)+52*(3*D*(1+2/δ))),by positivity,?_⟩
  intro N hN
  dsimp only
  let l:=fun j:ℕ=>G α*(Real.log (X N j)+κ α)*q (t N j)/X N j
  let a:=fun j:ℕ=>q (t N j)/X N j
  let b:=fun j:ℕ=>t N j*q (t N j)/X N j
  let k:=Real.log N+κ α
  have hp:0<N:=by linarith
  have hlog:=Real.log_nonneg hN
  obtain ⟨HA,HAb⟩:=cos_pairing 0 0 δ D hδ hD q q1 q2 Hq Hq1 Hq2 N hN
  simp only [zero_mul,add_zero,Real.cos_zero,mul_one,abs_zero,zero_pow (by norm_num : 2 ≠ 0)] at HA HAb
  obtain ⟨HB,HBb⟩:=moment_pairing δ D hδ hD q q1 q2 Hq Hq1 Hq2 N hN
  have HA':Summable a:=HA
  have HB':Summable b:=HB
  have E (j:ℕ):l j=G α*(k*a j+b j):=by
    have HX:0<X N j:=by unfold X;positivity
    have Ht:t N j=Real.log (X N j)-Real.log N:=by unfold t HilbertMidpointGeometry.node;rw [Real.log_div HX.ne' hp.ne']
    dsimp [l,k,a,b]
    rw [Ht]
    ring
  have HL:Summable l:=by
    apply ((HA'.mul_left k).add HB').mul_left (G α) |>.congr
    intro j;exact (E j).symm
  refine ⟨HL,?_⟩
  have HE:(∑' j:ℕ,l j)=G α*(k*(∑' j:ℕ,a j)+(∑' j:ℕ,b j)):=by
    simp_rw [E]
    rw [tsum_mul_left,Summable.tsum_add (HA'.mul_left k) HB',tsum_mul_left]
  rw [HE]
  have E2 : G α*(k*(∑' j:ℕ,a j)+(∑' j:ℕ,b j))-G α*(k*(∫ t in Ioi (0:ℝ),q t)+(∫ t in Ioi (0:ℝ),t*q t))=
      G α*(k*((∑' j:ℕ,a j)-(∫ t in Ioi (0:ℝ),q t))+((∑' j:ℕ,b j)-(∫ t in Ioi (0:ℝ),t*q t))) := by ring
  rw [E2,abs_mul]
  have hk:|k|≤(1+|κ α|)*(1+Real.log N):=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hlog]
    nlinarith [mul_nonneg (abs_nonneg (κ α)) hlog]
  have HAb':|(∑' j:ℕ,a j)-(∫ t in Ioi (0:ℝ),q t)|≤52*D/N^2:=by
    rw [abs_sub_comm];simpa [a] using HAb
  have HBb':|(∑' j:ℕ,b j)-(∫ t in Ioi (0:ℝ),t*q t)|≤52*(3*D*(1+2/δ))/N^2:=by
    rw [abs_sub_comm];exact HBb
  calc
    _ ≤ |G α| *(|k*((∑' j:ℕ,a j)-(∫ t in Ioi (0:ℝ),q t))|+|((∑' j:ℕ,b j)-(∫ t in Ioi (0:ℝ),t*q t))|):=mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)
    _ ≤ |G α| *((1+|κ α|)*(1+Real.log N)*(52*D/N^2)+52*(3*D*(1+2/δ))/N^2):=by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul hk HAb' (abs_nonneg _) (by positivity)) HBb') (abs_nonneg _)
    _ ≤ _ :=by
      apply (le_div_iff₀ (sq_pos_of_pos hp)).mpr
      field_simp [hp.ne']
      nlinarith [mul_nonneg (show 0≤|G α| *52*D*3*(δ+2) by positivity) hlog, mul_nonneg hδ.le hlog]

#print axioms leading_pairing
end HilbertCriticalLeadingPairing
