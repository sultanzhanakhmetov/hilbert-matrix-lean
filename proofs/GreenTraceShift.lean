import NuclearTrace
import TraceShiftScalar
import InfiniteGreenSpectral

open MeasureTheory Filter Finset
open scoped Topology InnerProductSpace ENNReal BigOperators
namespace GreenTraceShift
open NuclearTrace InfiniteGreenSpectral DualHahnHilbertBasis

abbrev Seq := lp (fun _ : ℕ => ℝ) 2

noncomputable def w (k : ℕ) : Seq :=
  ∑ i ∈ range (k+1), lp.single 2 i (1:ℝ)

theorem w_apply (k i : ℕ) : w k i=if i≤k then 1 else 0 := by
  unfold w
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  simp [Finset.mem_range,Nat.lt_succ_iff]

theorem w_inner (k : ℕ) : ⟪w k,w k⟫_ℝ = (k:ℝ)+1 := by
  rw [lp.inner_eq_tsum]
  have H (i : ℕ) : ⟪w k i,w k i⟫_ℝ = if i≤k then 1 else 0 := by
    rw [w_apply]
    split_ifs <;> norm_num
  simp_rw [H]
  rw [tsum_eq_sum (s:=range (k+1))]
  · calc
      _ = ∑ _i ∈ range (k+1), (1:ℝ) := by apply Finset.sum_congr rfl; intro i hi; rw [if_pos (by have H := Finset.mem_range.mp hi; omega)]
      _ = _ := by simp
  · intro i hi
    simp only [Finset.mem_range,Nat.lt_succ_iff] at hi
    rw [if_neg hi]

theorem w_norm_sq (k : ℕ) : ‖w k‖^2=(k:ℝ)+1 := by
  rw [← real_inner_self_eq_norm_sq,w_inner]

noncomputable def diffSeries (α : ℝ) (ha : 1/2≤α) : NuclearSeries Seq :=
  ⟨fun k => TraceShiftScalar.diff α k • w k,w,by
    have H := TraceShiftScalar.summable_rankOne_weights α ha
    apply H.congr
    intro k
    rw [norm_smul,Real.norm_eq_abs,mul_assoc (|TraceShiftScalar.diff α k|),← pow_two,w_norm_sq]
    ring⟩

theorem trace_diffSeries (α : ℝ) (ha : 1/2≤α) :
    (diffSeries α ha).trace=∑' k, TraceShiftScalar.traceTerm α k := by
  unfold NuclearSeries.trace diffSeries
  apply tsum_congr
  intro k
  simp only [real_inner_smul_right,w_inner]
  rw [mul_comm]
  exact TraceShiftScalar.traceTerm_eq α ha k

noncomputable def greenLinear (α : ℝ) : SpectralSpace α →ₗ[ℝ] SpectralSpace α where
  toFun f := RLp α • f
  map_add' f g := Lp.add_smul _ _ _
  map_smul' c f := by simpa using (Lp.smul_comm c (RLp α) f).symm

noncomputable def greenMult (α : ℝ) : SpectralSpace α →L[ℝ] SpectralSpace α :=
  (greenLinear α).mkContinuous ‖RLp α‖ (fun f => Lp.norm_smul_le (RLp α) f)

noncomputable def greenOp (α : ℝ) (ha : 1/2≤α) : Seq →L[ℝ] Seq :=
  (hilbertBasis α ha).repr.toLinearIsometry.toContinuousLinearMap.comp
    ((greenMult α).comp (hilbertBasis α ha).repr.symm.toLinearIsometry.toContinuousLinearMap)

theorem greenOp_single (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    greenOp α ha (lp.single 2 j (1:ℝ)) i =
      ∑' k : ℕ, 1/InfiniteGreenCore.c α (max i j+k) := by
  change (hilbertBasis α ha).repr (greenMult α ((hilbertBasis α ha).repr.symm (lp.single 2 j 1))) i =_
  rw [(hilbertBasis α ha).repr_symm_single,hilbertBasis_apply]
  change (hilbertBasis α ha).repr (Gvec α ha j) i=_
  rw [Gvec_coeff,explicit_green α ha]

theorem diff_summable (α : ℝ) (ha : 1/2≤α) : Summable (TraceShiftScalar.diff α) := by
  have H := (InfiniteGreenCore.resistance_summable α ha).sub
    (InfiniteGreenCore.resistance_summable (1/2) (by norm_num))
  exact H

theorem tail_tsum (f : ℕ → ℝ) (hf : Summable f) (m : ℕ) :
    (∑' k : ℕ, if m≤k then f k else 0) = ∑' k : ℕ, f (m+k) := by
  have H : Summable (fun k : ℕ => if m≤k then f k else 0) := by
    simpa only [← Set.piecewise_eq_indicator] using hf.indicator {k | m≤k}
  have H' := H.sum_add_tsum_nat_add m
  have H0 : (∑ k ∈ range m, if m≤k then f k else 0)=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [if_neg (by have H := Finset.mem_range.mp hk; omega)]
  rw [H0,zero_add] at H'
  rw [← H']
  simp [show ∀ k : ℕ, m≤k+m by omega,add_comm m]

theorem series_single (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    (diffSeries α ha).op (lp.single 2 j (1:ℝ)) i =
      ∑' k : ℕ, TraceShiftScalar.diff α (max i j+k) := by
  let e : Seq := lp.single 2 j (1:ℝ)
  have H := ((HilbertSpectralOperator.coordinate i).comp (ContinuousLinearMap.apply ℝ Seq e)).hasSum
    (diffSeries α ha).summable_op.hasSum
  change HasSum (fun k => rankOne ((diffSeries α ha).u k) ((diffSeries α ha).v k) e i)
    ((diffSeries α ha).op e i) at H
  have E (k : ℕ) : rankOne ((diffSeries α ha).u k) ((diffSeries α ha).v k) e i =
      if max i j≤k then TraceShiftScalar.diff α k else 0 := by
    rw [rankOne_apply]
    change ((⟪w k,e⟫_ℝ) • (TraceShiftScalar.diff α k • w k)) i=_
    rw [show ⟪w k,e⟫_ℝ=w k j by unfold e; rw [lp.inner_single_right]; simp]
    simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,w_apply]
    by_cases hi : i≤k <;> by_cases hj : j≤k <;> simp [hi,hj,max_le_iff]
  simp_rw [E] at H
  rw [← H.tsum_eq,tail_tsum _ (diff_summable α ha)]

theorem green_diff_single (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    ((greenOp α ha-greenOp (1/2) (by norm_num)) (lp.single 2 j (1:ℝ))) i =
        ∑' k, TraceShiftScalar.diff α (max i j+k) := by
  change greenOp α ha (lp.single 2 j 1) i-greenOp (1/2) (by norm_num) (lp.single 2 j 1) i=_
  rw [greenOp_single,greenOp_single]
  have h1 := InfiniteGreenCore.shifted_resistance_summable α ha (max i j)
  have h2 := InfiniteGreenCore.shifted_resistance_summable (1/2) (by norm_num) (max i j)
  rw [← h1.tsum_sub h2]
  rfl

/-- The actual Green operator difference equals the certified nuclear
series, as bounded operators on ℓ², not merely as entry arrays. -/
theorem green_diff_eq (α : ℝ) (ha : 1/2≤α) :
    greenOp α ha-greenOp (1/2) (by norm_num)=(diffSeries α ha).op := by
  apply lp.ext_continuousLinearMap (by norm_num : (2:ℝ≥0∞)≠⊤)
  intro j
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  funext i
  change ((greenOp α ha-greenOp (1/2) (by norm_num)) (lp.single 2 j z)) i =
    ((diffSeries α ha).op (lp.single 2 j z)) i
  have Hs : lp.single (E:=fun _ : ℕ => ℝ) 2 j z=z • lp.single 2 j (1:ℝ) := by
    rw [← lp.single_smul]; simp [smul_eq_mul]
  rw [Hs,map_smul,map_smul]
  change z*((greenOp α ha-greenOp (1/2) (by norm_num)) (lp.single 2 j 1)) i =
    z*((diffSeries α ha).op (lp.single 2 j 1)) i
  rw [green_diff_single α ha i j,series_single α ha i j]

noncomputable def canonicalBasis : HilbertBasis ℕ ℝ Seq :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℝ Seq)

theorem canonicalBasis_apply (i : ℕ) : canonicalBasis i=lp.single 2 i (1:ℝ) := by
  rw [← canonicalBasis.repr_symm_single]
  rfl

/-- Lemma 3.2 for the linear function U(u)=u: absolute trace convergence
and exact integral with kernel e^{-t/2}(e^{-bt}-1)/(1-e^{-t}). -/
theorem trace_shift_linear (α : ℝ) (ha : 1/2≤α) :
    (∑' i : ℕ, ((greenOp α ha-greenOp (1/2) (by norm_num)) (lp.single 2 i (1:ℝ))) i) =
      ∫ t in Set.Ioi (0:ℝ), (Real.exp (-α*t)-Real.exp (-t/2))/(1-Real.exp (-t)) := by
  rw [green_diff_eq α ha]
  have H := (diffSeries α ha).trace_eq_diagonal canonicalBasis
  simp_rw [canonicalBasis_apply,lp.inner_single_left] at H
  have H' : (diffSeries α ha).trace = ∑' i : ℕ, ((diffSeries α ha).op (lp.single 2 i (1:ℝ))) i := by
    simpa using H
  rw [← H',trace_diffSeries α ha,TraceShiftScalar.trace_shift_kernel α ha]

#print axioms w_norm_sq
#print axioms trace_diffSeries
#print axioms green_diff_eq
#print axioms trace_shift_linear
end GreenTraceShift
