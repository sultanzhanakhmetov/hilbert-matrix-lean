import LogEmbeddingLimit
import NuclearTrace

open Filter Set MeasureTheory NuclearTrace NuclearSeries
open scoped Topology ENNReal InnerProductSpace
namespace LogEmbeddingHalfline
open LogEmbeddingHilbert LogEmbeddingPointwise LogEmbeddingIndices LogEmbeddingProjection LogEmbeddingStrong LogEmbeddingDominated GreenTraceShift
set_option maxHeartbeats 1000000

noncomputable def cut (s : Set ℝ) (hs : MeasurableSet s) (f : H) : H :=
  ((Lp.memLp f).indicator hs).toLp (s.indicator f)

theorem cut_ae (s : Set ℝ) (hs : MeasurableSet s) (f : H) : ⇑(cut s hs f)=ᵐ[volume] s.indicator f :=
  MemLp.coeFn_toLp _

noncomputable def cutLinear (s : Set ℝ) (hs : MeasurableSet s) : H→ₗ[ℝ] H where
  toFun := cut s hs
  map_add' f g := by
    apply Lp.ext
    filter_upwards [cut_ae s hs (f+g),cut_ae s hs f,cut_ae s hs g,Lp.coeFn_add (cut s hs f) (cut s hs g),Lp.coeFn_add f g] with t h1 h2 h3 h4 h5
    rw [h1,h4]
    change s.indicator (⇑(f+g)) t=(cut s hs f) t+(cut s hs g) t
    rw [h2,h3]
    by_cases ht : t∈s
    · simp [Set.indicator_of_mem ht,h5,Pi.add_apply]
      exact h5
    · simp [Set.indicator_of_notMem ht]
  map_smul' c f := by
    change cut s hs (c•f)=c•cut s hs f
    apply Lp.ext
    filter_upwards [cut_ae s hs (c•f),cut_ae s hs f,Lp.coeFn_smul c (cut s hs f),Lp.coeFn_smul c f] with t h1 h2 h3 h4
    rw [h1,h3]
    change s.indicator (⇑(c•f)) t=c*(cut s hs f) t
    rw [h2]
    by_cases ht : t∈s
    · simp [Set.indicator_of_mem ht,h4]
    · simp [Set.indicator_of_notMem ht]

theorem cut_norm_le (s : Set ℝ) (hs : MeasurableSet s) (f : H) : ‖cut s hs f‖≤‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [cut_ae s hs f] with t ht
  rw [ht]
  by_cases H' : t∈s
  · rw [Set.indicator_of_mem H']
  · simp [Set.indicator_of_notMem H']

noncomputable def cutOp (s : Set ℝ) (hs : MeasurableSet s) : H→L[ℝ] H :=
  (cutLinear s hs).mkContinuous 1 (fun f => by simpa using cut_norm_le s hs f)

theorem cutOp_norm (s : Set ℝ) (hs : MeasurableSet s) : ‖cutOp s hs‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  simpa [cutOp] using cut_norm_le s hs f

noncomputable def negProj : H→L[ℝ] H := cutOp (Iio 0) measurableSet_Iio
noncomputable def posProj : H→L[ℝ] H := cutOp (Ici 0) measurableSet_Ici

theorem negProj_ae (f : H) : ⇑(negProj f)=ᵐ[volume] (Iio 0).indicator f :=
  cut_ae _ measurableSet_Iio f
theorem posProj_ae (f : H) : ⇑(posProj f)=ᵐ[volume] (Ici 0).indicator f :=
  cut_ae _ measurableSet_Ici f

theorem proj_add : negProj+posProj=(1:H→L[ℝ] H) := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (negProj f) (posProj f),negProj_ae f,posProj_ae f] with t h1 h2 h3
  change (negProj f+posProj f) t=f t
  rw [h1]
  change (negProj f) t+(posProj f) t=f t
  rw [h2,h3]
  rcases lt_or_ge t 0 with h|h
  · simp [Set.indicator_of_mem (show t∈Iio (0:ℝ) from h),Set.indicator_of_notMem (show t∉Ici (0:ℝ) from not_le_of_gt h)]
  · simp [Set.indicator_of_mem (show t∈Ici (0:ℝ) from h),Set.indicator_of_notMem (show t∉Iio (0:ℝ) from not_lt_of_ge h)]

noncomputable def prefixOp (n : ℕ) : Seq→L[ℝ] Seq :=
  ∑ j∈Finset.range n, rankOne (lp.single 2 j (1:ℝ)) (lp.single 2 j (1:ℝ))

theorem prefix_apply (n : ℕ) (f : Seq) (j : ℕ) : prefixOp n f j=if j<n then f j else 0 := by
  unfold prefixOp
  simp only [ContinuousLinearMap.sum_apply,lp.coeFn_sum,Finset.sum_apply,rankOne_apply,lp.coeFn_smul,Pi.smul_apply,lp.inner_single_left,lp.single_apply]
  by_cases h : j<n
  · rw [if_pos h,Finset.sum_eq_single j]
    · simp
    · intro k hk hkj
      simp [hkj,Ne.symm hkj]
    · exact fun H => (H (Finset.mem_range.mpr h)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k hk
    have hjk : j≠k := by intro H; subst k; exact h (Finset.mem_range.mp hk)
    simp [hjk,Ne.symm hjk]

theorem posIndex_lt_iff (n : ℕ) (t : ℝ) (h : 1≤posIndex n t) :
    idx n t<n ↔ t<0 := by
  have H : idx n t+1=posIndex n t := by unfold idx; omega
  constructor
  · intro hh
    have HH : posIndex n t≤n := by omega
    have HH' := Nat.lt_floor_add_one (((n:ℝ)+1)*Real.exp t)
    change ((n:ℝ)+1)*Real.exp t<(posIndex n t:ℝ)+1 at HH'
    have HN : (posIndex n t:ℝ)≤n := by exact_mod_cast HH
    apply Real.exp_lt_one_iff.mp
    nlinarith
  · intro ht
    have H1 := Real.exp_lt_one_iff.mpr ht
    have H2 := cell_lb n t h
    have H3 : (idx n t:ℝ)+1<(n:ℝ)+1 := by
      have H4 := mul_lt_mul_of_pos_left H1 (show 0<(n:ℝ)+1 by positivity)
      linarith
    exact_mod_cast (show (idx n t:ℝ)<n by linarith)

theorem embed_prefix (n : ℕ) (f : Seq) : embed n (prefixOp n f)=negProj (embed n f) := by
  apply Lp.ext
  filter_upwards [embed_ae n (prefixOp n f),embed_ae n f,negProj_ae (embed n f)] with t h1 h2 h3
  rw [h1,h3]
  unfold piece
  by_cases H' : 1≤posIndex n t
  · rw [if_pos H',prefix_apply]
    by_cases ht : t<0
    · rw [if_pos ((posIndex_lt_iff n t H').mpr ht),Set.indicator_of_mem (show t∈Iio (0:ℝ) from ht),h2]
      simp [piece,H']
    · rw [if_neg ((not_congr (posIndex_lt_iff n t H')).mpr ht),zero_div,Set.indicator_of_notMem (show t∉Iio (0:ℝ) from ht)]
  · rw [if_neg H']
    by_cases ht : t<0
    · rw [Set.indicator_of_mem (show t∈Iio (0:ℝ) from ht),h2]
      simp [piece,H']
    · rw [Set.indicator_of_notMem (show t∉Iio (0:ℝ) from ht)]

noncomputable def negEmbedded (n : ℕ) : H→L[ℝ] H := (E n).comp ((prefixOp n).comp (E n).adjoint)

theorem negEmbedded_eq (n : ℕ) : negEmbedded n=negProj.comp (P n) := by
  apply ContinuousLinearMap.ext
  intro f
  exact embed_prefix n ((E n).adjoint f)

theorem negEmbedded_strong (f : H) :
    Tendsto (fun n => negEmbedded n f) atTop (𝓝 (negProj f)) := by
  simp_rw [negEmbedded_eq,ContinuousLinearMap.comp_apply]
  exact negProj.continuous.continuousAt.tendsto.comp (P_strong f)

#print axioms cutOp_norm
#print axioms proj_add
#print axioms embed_prefix
#print axioms negEmbedded_strong
end LogEmbeddingHalfline
