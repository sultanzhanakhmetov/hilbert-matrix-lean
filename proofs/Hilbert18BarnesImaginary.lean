import Hilbert18BarnesBridge
open Complex Set Filter
namespace Hilbert18BarnesImaginary
open Hilbert18BarnesBridge Hilbert18BarnesStrip Hilbert18BarnesComplexCoeff HilbertContinuationCoefficient HilbertContinuationLog
set_option maxHeartbeats 1300000

noncomputable def Cbarnes (α:ℝ)(d:ℂ):ℂ:=CregB α d/d

theorem S_above(a:ℝ)(ha:0<a):S ((a:ℂ)*I)=(Real.sinh (Real.pi/2*a)/a:ℝ):=by
  have hn:(a:ℂ)*I≠0:=mul_ne_zero (ofReal_ne_zero.mpr ha.ne') I_ne_zero
  rw [S_eq _ hn,show ((Real.pi/2:ℝ):ℂ)*((a:ℂ)*I)=((Real.pi/2*a:ℝ):ℂ)*I by push_cast;ring,Complex.sin_mul_I,← Complex.ofReal_sinh]
  rw [mul_div_mul_right _ _ I_ne_zero,← Complex.ofReal_div]

theorem exact_above(a α:ℝ)(ha:0<a)(hα:1/2≤α):
    Cbarnes α ((a:ℂ)*I)=HilbertStatement.complexAmplitude α a (Real.cosh (Real.pi*a))/2:=by
  let d:ℂ:=(a:ℂ)*I
  have hd:d.re=0:=by simp [d,Complex.mul_re]
  have H:=Cwide_identity α hα d (by rw [hd];norm_num) (by rw [hd];norm_num)
  have Hs:0<Real.sinh (Real.pi/2*a)/a:=div_pos (Real.sinh_pos_iff.mpr (by positivity)) ha
  rw [Cwide_eq α d _ Hs (S_above a ha)] at H
  unfold Cbarnes
  change CregB α d/d=_
  rw [← H,← Cext]
  exact HilbertContinuationAbove.Cext_above a α ha hα

theorem exact_below(d α:ℝ)(hd:0<d)(hd1:d<1)(hα:1/2≤α):Cbarnes α (d:ℂ)=(HilbertBelowMain.C d α:ℂ):=by
  rw [Cbarnes,Hilbert18BarnesComplexRealEq.CregB_real d α hd hd1 hα]
  push_cast
  exact mul_div_cancel_left₀ _ (ofReal_ne_zero.mpr hd.ne')

theorem even_full(α:ℝ)(hα:1/2≤α)(d:ℂ)(hl:-2<d.re)(hu:d.re<2):AnalyticAt ℂ (fun z=>evenC z (α-1/2)) d:=evenC_analytic d (α-1/2) (by linarith) hl hu (S_slit d hl hu)

theorem even_symmetry(d:ℂ)(b:ℝ):evenC (-d) b=evenC d b:=by
  unfold evenC N
  rw [S_neg]
  congr 1
  ring_nf

#print axioms S_above
#print axioms exact_above
#print axioms exact_below
#print axioms even_full
#print axioms even_symmetry
end Hilbert18BarnesImaginary
