import Hilbert18BarnesReal
import Hilbert18BarnesTerms
open Finset
namespace Hilbert18BarnesAlgebra
open Hilbert18BarnesReal Hilbert18BarnesTerms
set_option maxHeartbeats 2000000

noncomputable def PL (x:ℝ):ℝ:=barnesLog (x/2)+barnesLog ((x+1)/2)

theorem pl_shift (x:ℝ)(hx:0<x):PL (x+2)=PL x+(1-x)*Real.log 2+Real.log Real.pi/2+Real.log (Real.Gamma x):=by
  unfold PL
  rw [show (x+2)/2=x/2+1 by ring,show (x+2+1)/2=(x+1)/2+1 by ring,
      barnes_log_shift _ (by positivity),barnes_log_shift _ (by positivity)]
  have H:=Real.Gamma_mul_Gamma_add_half (x/2)
  rw [show x/2+1/2=(x+1)/2 by ring,show 2*(x/2)=x by ring] at H
  have Hlog:=congrArg Real.log H
  rw [Real.log_mul (Real.Gamma_pos_of_pos (by positivity)).ne' (Real.Gamma_pos_of_pos (by positivity)).ne',
      Real.log_mul (by positivity) (Real.sqrt_pos.mpr Real.pi_pos).ne',
      Real.log_mul (Real.Gamma_pos_of_pos hx).ne' (by positivity),
      Real.log_rpow (by norm_num:0<(2:ℝ)),Real.log_sqrt Real.pi_pos.le] at Hlog
  linarith

theorem blog_shift_two (x:ℝ)(hx:0<x):barnesLog (x+2)=barnesLog x+2*Real.log (Real.Gamma (x+1))-Real.log x:=by
  rw [show x+2=x+1+1 by ring,barnes_log_shift _ (by positivity),barnes_log_shift _ hx,Real.Gamma_add_one hx.ne',Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
  ring

theorem raw_product (d b:ℝ):
    -(∑ i:Fin 26,(terms d b i).1*barnesLog ((terms d b i).2/2)) =
    -3/2*(PL 1+PL 2)+2*(PL (1/2+d)+PL (5/2-d))
    -1/2*(barnesLog d+barnesLog (2-d))
    +PL (1/2)+PL (3/2)-PL (b+1/2)-PL (b+3/2)
    +PL (b+d)+PL (b+2-d)-PL d-PL (2-d):=by
  simp only [Fin.sum_univ_succ,terms,Matrix.cons_val_zero,Matrix.cons_val_succ,Finset.univ_unique,Fin.default_eq_zero,Finset.sum_singleton]
  unfold PL
  have H1:barnesLog 1=0:=by
    have H:=congrArg Real.log barnes_one
    simpa [barnesG] using H
  ring_nf
  rw [H1]
  ring_nf

noncomputable def evenLog (d b:ℝ):ℝ:=
  (b-11/8-d^2/2)*Real.log 2-Real.log Real.pi+
  Real.log ((1-Real.cos (Real.pi*d))/d^2)/4+
  2*(PL (5/2+d)+PL (5/2-d))-3/2*(PL 1+PL 2)+
  PL (1/2)+PL (3/2)-PL (b+1/2)-PL (b+3/2)+
  PL (b+2+d)+PL (b+2-d)-PL (2+d)-PL (2-d)-
  (barnesLog (2+d)+barnesLog (2-d))/2

noncomputable def coeffLog (d b:ℝ):ℝ:=evenLog d b+3*d*Real.log 2+
  Real.log (Real.Gamma (1+d))+Real.log (Real.Gamma d)-
  2*Real.log (Real.Gamma (1/2+d))-Real.log (Real.Gamma (b+d))

theorem closed_log_product (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)
    (hc:0<1-Real.cos (Real.pi*d)):
    (-3/8+d-d^2/2)*Real.log 2+Real.log (1-Real.cos (Real.pi*d))/4-
      (∑ i:Fin 26,(terms d b i).1*barnesLog ((terms d b i).2/2))=coeffLog d b:=by
  rw [show (-3/8+d-d^2/2)*Real.log 2+Real.log (1-Real.cos (Real.pi*d))/4-
      (∑ i:Fin 26,(terms d b i).1*barnesLog ((terms d b i).2/2))=
      (-3/8+d-d^2/2)*Real.log 2+Real.log (1-Real.cos (Real.pi*d))/4+
      (-(∑ i:Fin 26,(terms d b i).1*barnesLog ((terms d b i).2/2))) by ring,raw_product]
  have Hc:=pl_shift (1/2+d) (by positivity)
  have Hb:=pl_shift (b+d) (by positivity)
  have Hd:=pl_shift d hd
  have HG:=blog_shift_two d hd
  rw [show 1/2+d+2=5/2+d by ring] at Hc
  rw [show b+d+2=b+2+d by ring] at Hb
  rw [show d+2=2+d by ring] at Hd HG
  rw [show d+1=1+d by ring] at HG
  unfold coeffLog evenLog
  rw [Real.log_div hc.ne' (pow_ne_zero _ hd.ne'),Real.log_pow]
  linarith only [Hc,Hb,Hd,HG]

#print axioms pl_shift
#print axioms blog_shift_two
#print axioms raw_product
#print axioms closed_log_product
end Hilbert18BarnesAlgebra
