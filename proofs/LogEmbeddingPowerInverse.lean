import LogEmbeddingFunctional
import Mathlib.Analysis.Normed.Algebra.Exponential

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingPowerInverse
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingStrong LogEmbeddingFunctional GreenTraceShift
open NuclearTrace NuclearSeries NormedSpace
set_option maxHeartbeats 1000000

local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H'
  have HH := congrArg (fun x : Seq => x 0) H'
  simpa [w_apply] using HH⟩⟩

theorem lift_pow_strong (A : Seq→L[ℝ] Seq) (B : H→L[ℝ] H)
    (hAB : ∀ f, Tendsto (fun n => lift n A f) atTop (𝓝 (B f))) (m : ℕ) (f : H) :
    Tendsto (fun n => lift n (A^m) f) atTop (𝓝 ((B^m) f)) := by
  induction m generalizing f with
  | zero => simpa [lift_one] using P_strong f
  | succ m ih =>
    simp only [pow_succ',lift_mul]
    exact strong_mul ‖A‖ (fun n => lift_norm n A) hAB ih f

theorem inverse_strong (A C : ℕ→H→L[ℝ] H) (B D : H→L[ℝ] H) (M : ℝ)
    (hA : ∀ f, Tendsto (fun n => A n f) atTop (𝓝 (B f)))
    (hC : ∀ n, ‖C n‖≤M) (hCA : ∀ n, C n * A n=1) (hBD : B*D=1)
    (f : H) : Tendsto (fun n => C n f) atTop (𝓝 (D f)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have HT := (tendsto_iff_norm_sub_tendsto_zero.mp (hA (D f))).const_mul M
  simp only [mul_zero] at HT
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) _ HT
  filter_upwards with n
  have H1 := congrArg (fun T : H→L[ℝ] H => T f) hBD
  change B (D f)=f at H1
  have H2 := congrArg (fun T : H→L[ℝ] H => T (D f)) (hCA n)
  change C n (A n (D f))=D f at H2
  rw [H1]
  have HE : C n f-D f= -(C n (A n (D f)-f)) := by
    rw [map_sub,H2,neg_sub]
  rw [HE,norm_neg]
  exact ((C n).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _))

#print axioms lift_pow_strong
#print axioms inverse_strong
end LogEmbeddingPowerInverse
