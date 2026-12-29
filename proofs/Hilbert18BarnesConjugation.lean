import Hilbert18BarnesImaginary
open Complex Set MeasureTheory
open scoped ComplexConjugate
namespace Hilbert18BarnesConjugation
open Hilbert18HurwitzComplexKernel Hilbert18HurwitzComplexAnalytic Hilbert18BarnesComplexCoeff Hilbert18BarnesStrip Hilbert18BarnesImaginary HilbertContinuationLog
set_option maxHeartbeats 1200000

theorem F_conj(q:ℂ)(t:ℝ):F (conj q) t=conj (F q t):=by
  unfold F
  simp [← Complex.exp_conj]
theorem R1_conj(q:ℂ)(t:ℝ):R1 (conj q) t=conj (R1 q t):=by
  unfold R1 u0
  rw [F_conj]
  split_ifs <;> simp [map_ofNat]
theorem R2_conj(q:ℂ)(t:ℝ):R2 (conj q) t=conj (R2 q t):=by
  unfold R2 u0 u1
  rw [F_conj]
  split_ifs <;> simp [map_ofNat]
theorem I1_conj(q:ℂ):I1 (conj q)=conj (I1 q):=by
  unfold I1
  rw [← integral_conj]
  congr with t
  rw [R1_conj]
  simp
theorem I2_conj(q:ℂ):I2 (conj q)=conj (I2 q):=by
  unfold I2
  rw [← integral_conj]
  congr with t
  rw [R2_conj]
  simp
theorem LB_conj(q:ℂ):LB (conj q)=conj (LB q):=by
  unfold LB LG u0 u1
  rw [I1_conj,I2_conj]
  simp [map_ofNat]
theorem PLc_conj(q:ℂ):PLc (conj q)=conj (PLc q):=by
  unfold PLc
  simp only [map_add,map_div₀,map_one]
  rw [← LB_conj,← LB_conj]
  simp [map_ofNat]
theorem N_conj(d:ℂ)(b:ℝ):N (conj d) b=conj (N d b):=by
  unfold N
  simp only [map_sub,map_add,map_mul,map_div₀,map_pow,Complex.conj_ofReal,map_one,← PLc_conj,← LB_conj]
  simp [map_ofNat,one_div]

theorem S_above_nonzero(a:ℝ)(ha:0<a):0<(S ((a:ℂ)*I)).re:=by
  rw [S_above a ha,Complex.ofReal_re]
  exact div_pos (Real.sinh_pos_iff.mpr (by positivity)) ha

theorem evenC_positive_above(a b:ℝ)(ha:0<a):0<(evenC ((a:ℂ)*I) b).re ∧ (evenC ((a:ℂ)*I) b).im=0:=by
  let d:ℂ:=(a:ℂ)*I
  have Hconj:conj d=-d:=by dsimp [d];simp
  have HN:N (-d) b=N d b:=by unfold N;ring_nf
  have H:=N_conj d b
  rw [Hconj,HN] at H
  have HI:(N d b).im=0:=by have HH:=congrArg Complex.im H; simp at HH;linarith
  have HS:0<Real.sinh (Real.pi/2*a)/a:=div_pos (Real.sinh_pos_iff.mpr (by positivity)) ha
  unfold evenC
  rw [S_above a ha,← Complex.ofReal_log HS.le]
  have E:N d b=((N d b).re:ℂ):=by apply Complex.ext <;> simp [HI]
  have HE:Complex.exp ((N d b).re+((Real.log (Real.sinh (Real.pi/2*a)/a)):ℂ)/2+(Real.log 2:ℂ)/4)=
      (Real.exp ((N d b).re+Real.log (Real.sinh (Real.pi/2*a)/a)/2+Real.log 2/4):ℂ):=by
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    rfl
  change 0<(Complex.exp (N d b+((Real.log _):ℂ)/2+(Real.log 2:ℂ)/4)).re ∧ (Complex.exp (N d b+((Real.log _):ℂ)/2+(Real.log 2:ℂ)/4)).im=0
  constructor
  · rw [E,HE];exact Real.exp_pos _
  · rw [E]; change (Complex.exp ((N d b).re+((Real.log (Real.sinh (Real.pi/2*a)/a)):ℂ)/2+(Real.log 2:ℂ)/4)).im=0;rw [HE];exact Complex.ofReal_im _

#print axioms F_conj
#print axioms R1_conj
#print axioms R2_conj
#print axioms I1_conj
#print axioms I2_conj
#print axioms LB_conj
#print axioms PLc_conj
#print axioms N_conj
#print axioms evenC_positive_above
end Hilbert18BarnesConjugation
