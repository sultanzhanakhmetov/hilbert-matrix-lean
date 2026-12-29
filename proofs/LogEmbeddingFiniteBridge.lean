import FiniteNuclearCrossTrace
import LogEmbeddingCorrectionTrace
import LogEmbeddingCommutator

open Filter Set MeasureTheory Finset NuclearTrace
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingFiniteBridge
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingHalfline LogEmbeddingAdjoint
open LogEmbeddingFunctional LogEmbeddingCompressionProj LogEmbeddingCommutator GreenSpectralCoercive CoerciveCompression
open GreenTraceShift GreenSmoothFunctional LogEmbeddingCompressionInverse LogEmbeddingSmoothHS
open FiniteExpDerivative FiniteCrossDerivative FiniteCompressionInverse FiniteNuclearCrossTrace
set_option maxHeartbeats 1000000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

noncomputable def cb (n : ℕ) (i : Fin n) : H := e n i
theorem cb_orthonormal (n : ℕ) : Orthonormal ℝ (cb n) :=
  (e_orthonormal n).comp Fin.val Fin.val_injective

theorem lift_rankOne (n : ℕ) (u v : Seq) : lift n (rankOne u v)=rankOne (E n u) (E n v) := by
  apply ContinuousLinearMap.ext
  intro x
  change E n (rankOne u v ((E n).adjoint x))=_
  rw [rankOne_apply,rankOne_apply,map_smul,ContinuousLinearMap.adjoint_inner_right]

theorem lift_sum {ι : Type} (s : Finset ι) (n : ℕ) (T : ι→Seq→L[ℝ] Seq) :
    lift n (∑ i∈s,T i)=∑ i∈s,lift n (T i) := by
  apply ContinuousLinearMap.ext
  intro x
  change E n ((∑ i∈s,T i) ((E n).adjoint x))=_
  simp only [ContinuousLinearMap.sum_apply,map_sum,lift,ContinuousLinearMap.comp_apply]

theorem prefix_as_projection (n : ℕ) : negEmbedded n=projection (cb n) := by
  rw [embedded_eq_lift,LogEmbeddingHalfline.prefixOp,lift_sum]
  simp_rw [lift_rankOne]
  rw [← Fin.sum_univ_eq_sum_range]
  unfold projection cb
  apply Finset.sum_congr rfl
  intro j hj
  change rankOne (embed n (lp.single 2 j.val (1:ℝ))) (embed n (lp.single 2 j.val (1:ℝ)))=_
  rw [embed_single]

theorem P_lift (n : ℕ) (A : Seq→L[ℝ] Seq) : P n*lift n A=lift n A := by
  rw [← lift_one,← lift_mul,one_mul]
theorem lift_P (n : ℕ) (A : Seq→L[ℝ] Seq) : lift n A*P n=lift n A := by
  rw [← lift_one,← lift_mul,mul_one]

theorem neg_lift_left (n : ℕ) (T : Seq→L[ℝ] Seq) :
    negProj*lift n T=negEmbedded n*lift n T := by
  rw [negEmbedded_eq]
  change _=(negProj*P n)*lift n T
  rw [mul_assoc,P_lift]

theorem neg_lift_right (n : ℕ) (T : Seq→L[ℝ] Seq) :
    lift n T*negProj=lift n T*negEmbedded n := by
  rw [negEmbedded_eq]
  change _=lift n T*(negProj*P n)
  rw [P_comm,← mul_assoc,lift_P]

theorem pos_lift_left (n : ℕ) (T : Seq→L[ℝ] Seq) :
    posProj*lift n T=(1-negEmbedded n)*lift n T := by
  have H : posProj=1-negProj := by rw [← proj_add]; abel
  rw [H,sub_mul,sub_mul,neg_lift_left]

theorem pos_lift_right (n : ℕ) (T : Seq→L[ℝ] Seq) :
    lift n T*posProj=lift n T*(1-negEmbedded n) := by
  have H : posProj=1-negProj := by rw [← proj_add]; abel
  rw [H,mul_sub,mul_sub,neg_lift_right]

theorem offN_projected (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (n : ℕ) :
    LogEmbeddingCorrectionTrace.offN α ha U n=
      negEmbedded n*lift n (smoothOp α ha U)*(1-negEmbedded n) := by
  unfold LogEmbeddingCorrectionTrace.offN
  rw [← mul_assoc,neg_lift_left, mul_assoc,pos_lift_right, ← mul_assoc]

theorem offNInv_projected (α : ℝ) (ha : 1/2≤α) (W : ℝ→ℝ)
    (hW : ContDiffOn ℝ 3 W (Icc 0 4)) (n : ℕ) :
    LogEmbeddingCorrectionTrace.offNInv α ha W n=
      (1-negEmbedded n)*lift n (smoothOp α ha W)*negEmbedded n*Ring.inverse (extendedN α ha W n) := by
  unfold LogEmbeddingCorrectionTrace.offNInv
  rw [LogEmbeddingCorrectionTrace.offN_adjoint α ha W hW]
  rw [neg_lift_right,← mul_assoc,pos_lift_left]

/-- Embedded prefix matrix entries of bounded operators are exactly their original entries. -/
theorem compression_lift (n : ℕ) (T : Seq→L[ℝ] Seq) :
    compression (cb n) (lift n T)=compression (fun i : Fin n => (lp.single 2 i.val (1:ℝ):Seq)) T := by
  ext i j
  unfold compression cb
  rw [← embed_single,← embed_single]
  change ⟪E n (lp.single 2 i.val (1:ℝ)),E n (T ((E n).adjoint (E n (lp.single 2 j.val (1:ℝ)))))⟫_ℝ=_
  have H := congrArg (fun A : Seq→L[ℝ] Seq => A (lp.single 2 j.val (1:ℝ))) (E_adjoint_self n)
  change (E n).adjoint (E n (lp.single 2 j.val (1:ℝ)))=lp.single 2 j.val (1:ℝ) at H
  rw [H]
  exact (embed n).inner_map_map _ _

#print axioms prefix_as_projection
#print axioms offN_projected
#print axioms offNInv_projected
#print axioms compression_lift
end LogEmbeddingFiniteBridge
