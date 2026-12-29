import LogEmbeddingFiniteBridge
import LogEmbeddingExpCorrection

open Filter Set MeasureTheory Finset Matrix NuclearTrace
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingFiniteDerivative
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingHalfline LogEmbeddingFunctional
open LogEmbeddingCompressionProj LogEmbeddingFiniteBridge GreenTraceShift GreenSmoothFunctional
open LogEmbeddingCompressionInverse LogEmbeddingCorrectionTrace LogEmbeddingExpCorrection
open GreenSpectralExp FiniteExpDerivative FiniteCrossDerivative FiniteCompressionInverse
open FiniteNuclearCrossTrace HilbertSchmidtNuclear LogEmbeddingSmoothHS
set_option maxHeartbeats 1800000
local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩
local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩

noncomputable def sb (n : ℕ) (i : Fin n) : Seq := lp.single 2 i.val (1:ℝ)
theorem sb_proj (n : ℕ) : projection (sb n)=prefixOp n := by
  unfold projection sb prefixOp
  rw [← Fin.sum_univ_eq_sum_range]

theorem compression_cross (n : ℕ) (T W : Seq→L[ℝ] Seq) :
    compression (sb n) (T*(1-projection (sb n))*W)=
      compression (cb n) (lift n T*(1-negEmbedded n)*lift n W) := by
  calc
    _ = compression (cb n) (lift n (T*(1-projection (sb n))*W)) := (compression_lift n _).symm
    _ = _ := by
      congr 1
      rw [sb_proj,lift_mul,lift_mul,lift_sub,lift_one,← embedded_eq_lift,mul_sub,mul_sub,LogEmbeddingFiniteBridge.lift_P,mul_one]

noncomputable def finiteCorrection (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  Real.log ((expCompression (sb n) (smoothOp α ha U) s).det)-
    s*(compression (sb n) (smoothOp α ha U)).trace

theorem finiteCorrection_deriv (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (n : ℕ) (s : ℝ) {κ : Type} (d : HilbertBasis κ ℝ H) :
    HasDerivAt (finiteCorrection α ha U n)
      (crossTrace d (offN α ha U n) (offNInv α ha (expSym s U) n)) s := by
  let W := expSym s U
  have hW := expSym_smooth s U hU
  obtain ⟨m,hm0,hm1,hm⟩ := expSym_lower s U hU
  have hS := (extended_unit α ha W hW m hm hm0 hm1).1 n
  let C := compression (cb n) (Ring.inverse (extendedN α ha W n))
  let TW := lift n (smoothOp α ha W)
  let TU := lift n (smoothOp α ha U)
  have HS : extendedN α ha W n=CoerciveCompression.extended (projection (cb n)) TW := by
    unfold extendedN TW
    rw [prefix_as_projection]
  have hC := compressed_inverse (cb n) (cb_orthonormal n) TW (HS ▸ hS)
  have E : compression (cb n) TW=expCompression (sb n) (smoothOp α ha U) s := by
    unfold TW W expCompression
    rw [smooth_exp_scaled α ha U hU s,compression_lift]
    rfl
  rw [← HS,E] at hC
  have HD := cross_deriv (sb n) (smoothOp α ha U) s C hC.1 hC.2
  have hA : HilbertSchmidtCore.IsHS d (offN α ha U n) := (offdiag_smooth_HSConv α ha U hU d).term n
  have hB := (offInv_HSConv α ha W hW m hm hm0 hm1 d).term n
  have Hcross : (C*compression (sb n) (smoothOp α ha U*(1-projection (sb n))*
        NormedSpace.exp ℝ (s • smoothOp α ha U))).trace =
      crossTrace d (offN α ha U n) (offNInv α ha W n) := by
    have hT : NormedSpace.exp ℝ (s • smoothOp α ha U)=smoothOp α ha W := smooth_exp_scaled α ha U hU s
    rw [hT,compression_cross]
    have H1 := offN_projected α ha U n
    have H2 := offNInv_projected α ha W hW n
    rw [prefix_as_projection] at H1 H2
    rw [HS] at H2
    have HA : HilbertSchmidtCore.IsHS d (projection (cb n)*TU*(1-projection (cb n))) := by
      change HilbertSchmidtCore.IsHS d (projection (cb n)*lift n (smoothOp α ha U)*(1-projection (cb n)))
      rw [← H1]; exact hA
    have HB : HilbertSchmidtCore.IsHS d ((1-projection (cb n))*TW*projection (cb n)*Ring.inverse (CoerciveCompression.extended (projection (cb n)) TW)) := by
      change HilbertSchmidtCore.IsHS d ((1-projection (cb n))*lift n (smoothOp α ha W)*projection (cb n)*Ring.inverse (CoerciveCompression.extended (projection (cb n)) TW))
      rw [← H2]; exact hB
    have HX := finite_cross_trace (cb n) (cb_orthonormal n) d TU TW (HS ▸ hS) HA HB
    rw [← crossTrace_eq d _ _ HA HB] at HX
    unfold TU TW at HX
    rw [← H1,← H2,← HS] at HX
    rw [HX,← prefix_as_projection]
  rw [Hcross] at HD
  exact HD

theorem finiteCorrection_deriv_limit (α : ℝ) (ha : 1/2≤α) (U : ℝ→ℝ)
    (hU : ContDiffOn ℝ 3 U (Icc 0 4)) (s : ℝ) {κ : Type} (d : HilbertBasis κ ℝ H) :
    Tendsto (fun n => deriv (finiteCorrection α ha U n) s) atTop
      (𝓝 (crossTrace d (offLim α ha U) (offLimInv α ha (expSym s U)))) := by
  simp_rw [(finiteCorrection_deriv α ha U hU _ s d).deriv]
  exact exp_crossTrace_limit α ha U hU s d

#print axioms finiteCorrection_deriv
#print axioms finiteCorrection_deriv_limit
end LogEmbeddingFiniteDerivative
