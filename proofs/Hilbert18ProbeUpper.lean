import Hilbert18RootProductBound
open Set
namespace Hilbert18ProbeUpper
open Hilbert18RootProductBound

theorem numeric_upper (p q r:ℝ)
    (hp:|p-1/2|≤1/200) (hq:|q-Real.sqrt 3/2|≤1/200)
    (hr:|r-1|≤1/200) :
    q^2/(p*r)≤8/5 := by
  have hp0:0<p:=by linarith [(abs_le.mp hp).1]
  have hr0:0<r:=by linarith [(abs_le.mp hr).1]
  have hs:Real.sqrt 3≤7/4:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ)),Real.sqrt_nonneg 3]
  have hs0:1<Real.sqrt 3:=by nlinarith [Real.sq_sqrt (by norm_num:0≤(3:ℝ)),Real.sqrt_nonneg 3]
  have hq0:0≤q:=by linarith [(abs_le.mp hq).1]
  have hq1:q≤22/25:=by linarith [(abs_le.mp hq).2]
  have Hq:q^2≤(22/25:ℝ)^2:=pow_le_pow_left₀ hq0 hq1 2
  have Hpr:(99/200:ℝ)*(199/200)≤p*r:=mul_le_mul (by linarith [(abs_le.mp hp).1]) (by linarith [(abs_le.mp hr).1]) (by norm_num) hp0.le
  exact (div_le_iff₀ (mul_pos hp0 hr0)).mpr (by nlinarith)

theorem probe_numeric (f:ℝ→ℝ) (x d H:ℝ) (hH:0<H)
    (hp:abs (abs (f (x-d))/H-1/2)≤1/200)
    (hq:abs (abs (f x)/H-Real.sqrt 3/2)≤1/200)
    (hr:abs (abs (f (x+d))/H-1)≤1/200) :mid f x d≤8/5 := by
  have HH:=numeric_upper (|f (x-d)|/H) (|f x|/H) (|f (x+d)|/H) hp hq hr
  have E:(|f x|/H)^2/(|f (x-d)|/H*(|f (x+d)|/H))=mid f x d:=by
    unfold mid
    rw [abs_mul,div_pow,sq_abs,div_mul_div_comm]
    field_simp [hH.ne']
  rwa [E] at HH

#print axioms numeric_upper
#print axioms probe_numeric
end Hilbert18ProbeUpper
