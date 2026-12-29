import CircleDiagonal

open MeasureTheory Set Filter Complex
open scoped Topology
namespace CircleDiagonalSigned
open DoubleSeriesShift DoubleSeriesComplex CircleDiagonal
set_option maxHeartbeats 1000000

theorem geometric_norm2 (d1 d2 : ℂ) (h1 : ‖d1‖<1) (h2 : ‖d2‖<1) :
    Summable (fun mn : ℕ×ℕ => ‖d1^mn.1*d2^mn.2‖) := by
  simp_rw [norm_mul,norm_pow]
  exact (summable_geometric_of_lt_one (norm_nonneg d1) h1).mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg d2) h2) (fun _ => by positivity) (fun _ => by positivity)

theorem geometric_eval2 (d1 d2 z u : ℂ) (h1 : ‖d1‖<1) (h2 : ‖d2‖<1) (hz : ‖z‖≤1) (hu : ‖u‖≤1) :
    EvalC (fun mn => d1^mn.1*d2^mn.2) z u=(1-d1*z)⁻¹*(1-d2*u)⁻¹ := by
  have HS := (weighted_normC _ (geometric_norm2 d1 d2 h1 h2) z u hz hu).of_norm
  have HH (m n : ℕ) : d1^m*d2^n*z^m*u^n=(d1*z)^m*(d2*u)^n := by rw [mul_pow,mul_pow]; ring
  unfold EvalC
  rw [HS.tsum_prod]
  simp_rw [HH,tsum_mul_left]
  rw [tsum_mul_right,tsum_geometric_of_norm_lt_one,tsum_geometric_of_norm_lt_one]
  · exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hu).trans_lt h2)
  · exact (norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt h1)

theorem geometric_mean2 (d1 d2 : ℂ) (h1 : ‖d1‖<1) (h2 : ‖d2‖<1) :
    mean (fun x => (1-d1*e x)⁻¹*(1-d2*e (-x))⁻¹)=(1-d1*d2)⁻¹ := by
  have H := mean_eval (fun mn => d1^mn.1*d2^mn.2) (geometric_norm2 d1 d2 h1 h2)
  have E (x : ℝ) := geometric_eval2 d1 d2 (e x) (e (-x)) h1 h2 (le_of_eq (e_norm x)) (le_of_eq (e_norm (-x)))
  simp_rw [E] at H
  rw [H]
  simp_rw [← mul_pow]
  exact tsum_geometric_of_norm_lt_one ((norm_mul_le _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) h2.le).trans_lt h1))

theorem mean_eval_neg (A : Array) (hA : Summable fun mn => ‖A mn‖) :
    mean (fun x => EvalC A (e x) (-e (-x)))=∑' n : ℕ, A (n,n)*(-1:ℂ)^n := by
  let B : Array := fun mn => A mn*(-1:ℂ)^mn.2
  have hB : Summable fun mn => ‖B mn‖ := by simpa [B,norm_mul,norm_pow] using hA
  have E (x : ℝ) : EvalC B (e x) (e (-x))=EvalC A (e x) (-e (-x)) := by
    unfold EvalC B
    apply tsum_congr
    intro mn
    rw [show -e (-x)=(-1:ℂ)*e (-x) by ring,mul_pow]
    ring
  have H := mean_eval B hB
  simpa only [E,B] using H

#print axioms geometric_eval2
#print axioms geometric_mean2
#print axioms mean_eval_neg
end CircleDiagonalSigned
