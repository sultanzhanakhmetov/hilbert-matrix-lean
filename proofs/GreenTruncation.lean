import GreenTraceShift
import NuclearStrong
import HilbertFiniteCharacteristic

open Filter Finset MeasureTheory NuclearTrace NuclearSeries InfiniteGreenCore
open scoped Topology InnerProductSpace ENNReal
namespace GreenTruncation
open GreenTraceShift

noncomputable def finiteOp (α : ℝ) (n : ℕ) : Seq →L[ℝ] Seq :=
  ∑ k ∈ range n, rankOne ((1/c α k) • w k) (w k)

theorem RLp_norm_bound (α : ℝ) : ‖InfiniteGreenSpectral.RLp α‖≤4 := by
  unfold InfiniteGreenSpectral.RLp
  rw [Lp.norm_def,eLpNorm_congr_ae (InfiniteGreenSpectral.R_memLp α).coeFn_toLp,eLpNorm_exponent_top]
  apply ENNReal.toReal_le_of_le_ofReal (by norm_num)
  apply eLpNormEssSup_le_of_ae_bound
  exact ae_of_all _ (fun y => by rw [Real.norm_eq_abs,abs_of_nonneg (InfiniteGreenSpectral.R_bounds y).1]; exact (InfiniteGreenSpectral.R_bounds y).2)

theorem green_norm_bound (α : ℝ) (ha : 1/2≤α) : ‖greenOp α ha‖≤4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  change ‖(DualHahnHilbertBasis.hilbertBasis α ha).repr
    (greenMult α ((DualHahnHilbertBasis.hilbertBasis α ha).repr.symm f))‖≤_
  rw [LinearIsometryEquiv.norm_map]
  exact (Lp.norm_smul_le (InfiniteGreenSpectral.RLp α) _).trans
    (by rw [LinearIsometryEquiv.norm_map]; exact mul_le_mul_of_nonneg_right (RLp_norm_bound α) (norm_nonneg _))

theorem finiteOp_single (α : ℝ) (n i j : ℕ) :
    finiteOp α n (lp.single 2 j (1:ℝ)) i =
      ∑ k ∈ range n, if max i j≤k then 1/c α k else 0 := by
  unfold finiteOp
  simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rw [rankOne_apply]
  change ((⟪w k,lp.single 2 j (1:ℝ)⟫_ℝ) • ((1/c α k) • w k)) i=_
  rw [lp.inner_single_right]
  simp only [real_inner_comm,real_inner_eq_re_inner, RCLike.re_to_real] <;> try simp
  simp only [lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,w_apply]
  by_cases hi : i≤k <;> by_cases hj : j≤k <;> simp [hi,hj,max_le_iff]

theorem finiteOp_single_le (α : ℝ) (ha : 1/2≤α) (n i j : ℕ) :
    0≤finiteOp α n (lp.single 2 j (1:ℝ)) i ∧
      finiteOp α n (lp.single 2 j (1:ℝ)) i ≤ greenOp α ha (lp.single 2 j (1:ℝ)) i := by
  rw [finiteOp_single,greenOp_single,← tail_tsum _ (resistance_summable α ha)]
  have H : ∀ k : ℕ, 0≤(if max i j≤k then 1/c α k else 0) := by
    intro k
    split_ifs
    · unfold c
      have hh : 0<α := by linarith
      positivity
    · norm_num
  refine ⟨Finset.sum_nonneg (fun k _ => H k),?_⟩
  have HS : Summable (fun k : ℕ => if max i j≤k then 1/c α k else 0) := by
    simpa only [← Set.piecewise_eq_indicator] using (resistance_summable α ha).indicator {k | max i j≤k}
  exact HS.sum_le_tsum _ (fun k hk => H k)

theorem finiteOp_single_tendsto (α : ℝ) (ha : 1/2≤α) (i j : ℕ) :
    Tendsto (fun n => finiteOp α n (lp.single 2 j (1:ℝ)) i) atTop
      (𝓝 (greenOp α ha (lp.single 2 j (1:ℝ)) i)) := by
  simp_rw [finiteOp_single,greenOp_single,← tail_tsum _ (resistance_summable α ha)]
  have HS : Summable (fun k : ℕ => if max i j≤k then 1/c α k else 0) := by
    simpa only [← Set.piecewise_eq_indicator] using (resistance_summable α ha).indicator {k | max i j≤k}
  exact HS.hasSum.tendsto_sum_nat

local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

theorem finiteOp_diff (α : ℝ) (ha : 1/2≤α) (n : ℕ) :
    finiteOp α n-finiteOp (1/2) n=((diffSeries α ha).truncate n).op := by
  rw [prefix_op,finiteOp,finiteOp,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  apply ContinuousLinearMap.ext
  intro x
  simp only [ContinuousLinearMap.sub_apply,rankOne_apply]
  change _ = ⟪w k,x⟫_ℝ • (TraceShiftScalar.diff α k • w k)
  unfold TraceShiftScalar.diff
  rw [← smul_sub,← sub_smul]
  rfl


noncomputable def absSeq (x : Seq) : Seq :=
  ⟨fun j => |x j|, by
    apply memℓp_gen
    simpa only [Real.norm_eq_abs,abs_abs] using (lp.memℓp x).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)⟩

theorem norm_sq_tsum (x : Seq) : ‖x‖^2=∑' i, |x i|^2 := by
  have H := (lp.hasSum_norm (by norm_num : 0<(2:ℝ≥0∞).toReal) x).tsum_eq
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs] using H.symm

theorem absSeq_norm (x : Seq) : ‖absSeq x‖=‖x‖ := by
  have E : ‖absSeq x‖^2=‖x‖^2 := by
    rw [norm_sq_tsum,norm_sq_tsum]
    simp [absSeq]
  nlinarith [norm_nonneg (absSeq x),norm_nonneg x]

theorem op_entry_hasSum (A : Seq →L[ℝ] Seq) (x : Seq) (i : ℕ) :
    HasSum (fun j => x j * A (lp.single 2 j (1:ℝ)) i) (A x i) := by
  have H := ((HilbertSpectralOperator.coordinate i).comp A).hasSum
    (lp.hasSum_single (by norm_num : (2:ℝ≥0∞)≠⊤) x)
  convert H using 1
  funext j
  have E : lp.single (E:=fun _ : ℕ => ℝ) 2 j (x j) = (x j) • lp.single 2 j (1:ℝ) := by
    rw [← lp.single_smul]; simp
  rw [E,map_smul]
  rfl

theorem entry_bound (α : ℝ) (ha : 1/2≤α) (n i : ℕ) (x : Seq) :
    |finiteOp α n x i| ≤ greenOp α ha (absSeq x) i := by
  let g := fun j => |x j| * greenOp α ha (lp.single 2 j (1:ℝ)) i
  have Hg : HasSum g (greenOp α ha (absSeq x) i) := op_entry_hasSum _ _ _
  have Hn : HasSum (fun j => x j * finiteOp α n (lp.single 2 j (1:ℝ)) i)
    (finiteOp α n x i) := op_entry_hasSum _ _ _
  have Hbound (j : ℕ) : ‖x j * finiteOp α n (lp.single 2 j (1:ℝ)) i‖≤g j := by
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (finiteOp_single_le α ha n i j).1]
    exact mul_le_mul_of_nonneg_left (finiteOp_single_le α ha n i j).2 (abs_nonneg _)
  rw [← Hn.tsum_eq,← Hg.tsum_eq,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm (Hg.summable.of_nonneg_of_le (fun _ => norm_nonneg _) Hbound)).trans
    (Summable.tsum_le_tsum Hbound (Hg.summable.of_nonneg_of_le (fun _ => norm_nonneg _) Hbound) Hg.summable)

theorem finiteOp_norm_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) : ‖finiteOp α n‖≤4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have H : ‖finiteOp α n x‖≤‖greenOp α ha (absSeq x)‖ := by
    have E : ‖finiteOp α n x‖^2≤‖greenOp α ha (absSeq x)‖^2 := by
      rw [norm_sq_tsum,norm_sq_tsum]
      apply Summable.tsum_le_tsum
      · intro i
        have HH := entry_bound α ha n i x
        exact pow_le_pow_left₀ (abs_nonneg _) (HH.trans (le_abs_self _)) 2
      · simpa only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two] using (lp.memℓp (finiteOp α n x)).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
      · simpa only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two] using (lp.memℓp (greenOp α ha (absSeq x))).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
    nlinarith [norm_nonneg (finiteOp α n x),norm_nonneg (greenOp α ha (absSeq x))]
  exact H.trans (((greenOp α ha).le_opNorm _).trans (by rw [absSeq_norm]; gcongr; exact green_norm_bound α ha))

theorem entry_tendsto (α : ℝ) (ha : 1/2≤α) (i : ℕ) (x : Seq) :
    Tendsto (fun n => finiteOp α n x i) atTop (𝓝 (greenOp α ha x i)) := by
  let g := fun j => |x j| * greenOp α ha (lp.single 2 j (1:ℝ)) i
  have Hg : HasSum g (greenOp α ha (absSeq x) i) := op_entry_hasSum _ _ _
  have HT := tendsto_tsum_of_dominated_convergence (bound:=g) Hg.summable
    (fun j => (finiteOp_single_tendsto α ha i j).const_mul (x j))
    (Eventually.of_forall (fun n j => by
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (finiteOp_single_le α ha n i j).1]
      exact mul_le_mul_of_nonneg_left (finiteOp_single_le α ha n i j).2 (abs_nonneg _)))
  have E (n : ℕ) := (op_entry_hasSum (finiteOp α n) x i).tsum_eq
  have E' := (op_entry_hasSum (greenOp α ha) x i).tsum_eq
  simp_rw [E,E'] at HT
  exact HT

theorem finiteOp_strong (α : ℝ) (ha : 1/2≤α) (x : Seq) :
    Tendsto (fun n => finiteOp α n x) atTop (𝓝 (greenOp α ha x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g := greenOp α ha (absSeq x)
  have HS : Summable (fun i => 4*|g i|^2) := by
    have H := (lp.memℓp g).summable (by norm_num : 0<(2:ℝ≥0∞).toReal)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs] using H.mul_left 4
  have HL (i : ℕ) : |greenOp α ha x i|≤g i := by
    apply le_of_tendsto ((continuous_abs.tendsto _).comp (entry_tendsto α ha i x))
    exact Eventually.of_forall (fun n => entry_bound α ha n i x)
  have HTi (i : ℕ) : Tendsto (fun n => |finiteOp α n x i-greenOp α ha x i|^2) atTop (𝓝 (0:ℝ)) := by
    have hh := ((entry_tendsto α ha i x).sub_const (greenOp α ha x i))
    rw [sub_self] at hh
    simpa only [Function.comp_def,abs_zero,zero_pow (by norm_num : (2:ℕ)≠0)] using ((continuous_abs.tendsto 0).comp hh).pow 2
  have HT := tendsto_tsum_of_dominated_convergence (bound:=fun i => 4*|g i|^2) HS
    HTi
    (Eventually.of_forall (fun n i => by
      have H := (abs_sub_le (finiteOp α n x i) 0 (greenOp α ha x i))
      rw [sub_zero,zero_sub,abs_neg] at H
      have H' := H.trans (add_le_add (entry_bound α ha n i x) (HL i))
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      nlinarith [abs_nonneg (finiteOp α n x i-greenOp α ha x i),abs_nonneg (g i),
        mul_nonneg (show 0≤2*|g i|-|finiteOp α n x i-greenOp α ha x i| by linarith [le_abs_self (g i)])
          (show 0≤2*|g i|+|finiteOp α n x i-greenOp α ha x i| by positivity)]))
  simp only [sub_self,abs_zero,zero_pow (by norm_num : (2:ℕ)≠0),tsum_zero] at HT
  have HH : Tendsto (fun n => ‖finiteOp α n x-greenOp α ha x‖^2) atTop (𝓝 0) := by
    simpa only [norm_sq_tsum,lp.coeFn_sub,Pi.sub_apply] using HT
  have H := (Real.continuous_sqrt.tendsto 0).comp HH
  simpa [Function.comp_def,Real.sqrt_sq_eq_abs,abs_of_nonneg (norm_nonneg _)] using H


theorem finiteOp_entry (α : ℝ) (n : ℕ) (i j : Fin n) :
    finiteOp α n (lp.single 2 j.val (1:ℝ)) i.val = HilbertOscillations.R n α i j := by
  rw [finiteOp_single,HilbertOscillations.R_apply]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl
  intro k hk
  simp [max_le_iff,InfiniteGreenCore.c,HilbertOscillations.d,one_div]

theorem finiteOp_zero_col (α : ℝ) (n i j : ℕ) (h : n ≤ j) :
    finiteOp α n (lp.single 2 j (1:ℝ)) i=0 := by
  rw [finiteOp_single]
  apply Finset.sum_eq_zero
  intro k hk
  have H := Finset.mem_range.mp hk
  simp [max_le_iff,show ¬j ≤ k by omega]

theorem finiteOp_zero_row (α : ℝ) (n i j : ℕ) (h : n ≤ i) :
    finiteOp α n (lp.single 2 j (1:ℝ)) i=0 := by
  rw [finiteOp_single]
  apply Finset.sum_eq_zero
  intro k hk
  have H := Finset.mem_range.mp hk
  simp [max_le_iff,show ¬i ≤ k by omega]

/-- The logarithmic trace series of the two actual finite Green compressions
converges to the infinite logarithmic trace series, uniformly controlled by
the nuclear difference and the spectral norm 4. -/
theorem green_log_trace_limit (α : ℝ) (ha : 1/2≤α) (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) :
    Tendsto (fun n => (((diffSeries α ha).truncate n).logDifference
      (finiteOp α n) (finiteOp (1/2) n) 4 (by norm_num)
      (finiteOp_norm_bound α ha n) (finiteOp_norm_bound (1/2) (by norm_num) n) r hr hr4).trace)
        atTop (𝓝 (((diffSeries α ha).logDifference (greenOp α ha) (greenOp (1/2) (by norm_num))
          4 (by norm_num) (green_norm_bound α ha) (green_norm_bound (1/2) (by norm_num)) r hr hr4).trace)) := by
  exact (diffSeries α ha).prefix_log_trace_tendsto _ _ _ _ 4 (by norm_num)
    (finiteOp_norm_bound α ha) (finiteOp_norm_bound (1/2) (by norm_num))
    (finiteOp_strong α ha) (finiteOp_strong (1/2) (by norm_num))
    (green_norm_bound α ha) (green_norm_bound (1/2) (by norm_num)) r hr hr4

#print axioms finiteOp_entry
#print axioms green_log_trace_limit
#print axioms finiteOp_diff
#print axioms green_norm_bound
#print axioms finiteOp_single_le
#print axioms finiteOp_single_tendsto
#print axioms finiteOp_norm_bound
#print axioms finiteOp_strong
end GreenTruncation
