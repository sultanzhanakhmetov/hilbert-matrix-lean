import GreenFiniteTrace
import Mathlib.LinearAlgebra.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Matrix Finset NuclearTrace NuclearSeries
open scoped BigOperators
namespace FiniteLogDet

variable {n : ℕ}

/-- Powers under an explicit change of basis. -/
theorem conjugate_pow (U V D : Matrix (Fin n) (Fin n) ℝ)
    (hUV : U*V=1) (hVU : V*U=1) (m : ℕ) :
    (U*D*V)^m=U*D^m*V := by
  induction m with
  | zero => simpa using hUV.symm
  | succ m ih =>
    rw [pow_succ,ih,pow_succ]
    calc
      _ = U*D^m*(V*U)*D*V := by noncomm_ring
      _ = _ := by rw [hVU,mul_one]; noncomm_ring

/-- Real log-determinant expansion for a matrix with a real spectral
diagonalization and all eigenvalues strictly inside the Taylor disk. -/
theorem logdet_of_diag (A U V : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hUV : U*V=1) (hVU : V*U=1) (hA : A=U*diagonal lam*V)
    (r : ℝ) (hr : ∀ i, |r*lam i|<1) :
    HasSum (fun m : ℕ => logCoeff r m * (A^(m+1)).trace)
      (Real.log ((1-r • A).det)) := by
  have HP (m : ℕ) : (A^m).trace=∑ i, (lam i)^m := by
    rw [hA,conjugate_pow U V _ hUV hVU m,Matrix.trace_mul_comm,← mul_assoc,hVU,one_mul,Matrix.diagonal_pow,Matrix.trace_diagonal]
    simp only [Pi.pow_apply]
  have HD : (1-r • A).det=∏ i, (1-r*lam i) := by
    have E : 1-r • A=U*(1-r • diagonal lam)*V := by
      rw [hA,Matrix.mul_sub,Matrix.sub_mul,mul_one,hUV,Matrix.mul_smul,Matrix.smul_mul]
    rw [E,Matrix.det_mul,Matrix.det_mul]
    have Hdet : U.det*V.det=1 := by rw [← Matrix.det_mul,hUV,Matrix.det_one]
    have Hdiag : 1-r • diagonal lam=diagonal (fun i => 1-r*lam i) := by
      ext i j
      by_cases hh : i=j
      · subst j; simp [Matrix.one_apply]
      · simp [Matrix.one_apply,hh]
    rw [Hdiag,Matrix.det_diagonal]
    calc
      _ = (U.det*V.det)*(∏ i, (1-r*lam i)) := by ring
      _ = _ := by rw [Hdet,one_mul]
  have hpos (i : Fin n) : 0<1-r*lam i := by have H := (abs_lt.mp (hr i)).2; linarith
  rw [HD,Real.log_prod univ (fun i => 1-r*lam i) (fun i _ => ne_of_gt (hpos i))]
  have H (i : Fin n) : HasSum (fun m : ℕ => logCoeff r m * (lam i)^(m+1))
      (Real.log (1-r*lam i)) := by
    have HH := (Real.hasSum_pow_div_log_of_abs_lt_one (hr i)).neg
    convert HH using 1
    · funext m
      rw [logCoeff,mul_pow]
      push_cast
      ring
    · ring
  have HS := hasSum_sum (s:=univ) (fun i _ => H i)
  simp_rw [HP,Finset.mul_sum]
  exact HS

theorem logdet_hermitian (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (r : ℝ) (hr : ∀ i, |r*hA.eigenvalues i|<1) :
    HasSum (fun m : ℕ => logCoeff r m * (A^(m+1)).trace)
      (Real.log ((1-r • A).det)) := by
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let V := star U
  have hUV : U*V=1 := unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hVU : V*U=1 := unitary.coe_star_mul_self hA.eigenvectorUnitary
  apply logdet_of_diag A U V hA.eigenvalues hUV hVU _ r hr
  simpa [U,V,Function.comp_def] using hA.spectral_theorem

#print axioms conjugate_pow
#print axioms logdet_of_diag
#print axioms logdet_hermitian
end FiniteLogDet
