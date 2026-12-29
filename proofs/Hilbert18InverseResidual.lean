import Mathlib
namespace Hilbert18InverseResidual
set_option maxHeartbeats 1000000

theorem inverse_residual (t x ρ η C M:ℝ)(ht:1≤t)(hx:0≤x)(hM:0≤M)(hC:0≤C)
    (hbound:t*x≤M)(herr:|t*x+η*x^3-ρ|≤C/t^5):
    |x-(ρ/t-η*ρ^3/t^4)|≤(C+|η| *(C+|η| *M^3)*(M^2+M*|ρ| +ρ^2))/t^6:=by
  have htp:0<t:=by linarith
  let u:=t*x
  have hu:0≤u:=by dsimp [u];positivity
  have hum:u≤M:=hbound
  have E:x=u/t:=by dsimp [u];field_simp [htp.ne']
  have H:|u+η*u^3/t^3-ρ|≤C/t^5:=by rw [E] at herr;convert herr using 1;congr 1;field_simp [htp.ne'] <;> ring
  have H3:t^3≤t^5:=by nlinarith [mul_nonneg (pow_nonneg htp.le 3) (show 0≤t^2-1 by nlinarith)]
  have Hc:|η*u^3/t^3|≤|η| *M^3/t^3:=by
    rw [abs_div,abs_mul,abs_of_nonneg (pow_nonneg hu _),abs_of_pos (pow_pos htp _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hum 3) (abs_nonneg _)) (pow_nonneg htp.le _)
  have Hdiff:|u-ρ|≤(C+|η| *M^3)/t^3:=by
    rw [show u-ρ=(u+η*u^3/t^3-ρ)-η*u^3/t^3 by ring]
    refine (abs_sub _ _).trans ?_
    calc
      _ ≤ C/t^5+|η| *M^3/t^3:=add_le_add H Hc
      _ ≤ C/t^3+|η| *M^3/t^3:=add_le_add_right (div_le_div_of_nonneg_left hC (pow_pos htp _) H3) _
      _ = _:=by ring
  have HC:|u^3-ρ^3|≤((C+|η| *M^3)/t^3)*(M^2+M*|ρ| +ρ^2):=by
    rw [show u^3-ρ^3=(u-ρ)*(u^2+u*ρ+ρ^2) by ring,abs_mul]
    apply mul_le_mul Hdiff _ (abs_nonneg _) (by positivity)
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans ?_
    rw [abs_of_nonneg (sq_nonneg u),abs_of_nonneg (sq_nonneg ρ),abs_mul,abs_of_nonneg hu]
    linarith [pow_le_pow_left₀ hu hum 2,mul_le_mul_of_nonneg_right hum (abs_nonneg ρ)]
  have Hbig:|u-(ρ-η*ρ^3/t^3)|≤(C+|η| *(C+|η| *M^3)*(M^2+M*|ρ| +ρ^2))/t^5:=by
    rw [show u-(ρ-η*ρ^3/t^3)=(u+η*u^3/t^3-ρ)-η*(u^3-ρ^3)/t^3 by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_mul,abs_of_pos (pow_pos htp _)]
    have Hmul:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HC (abs_nonneg η)) (pow_nonneg htp.le 3)
    refine (add_le_add H Hmul).trans ?_
    have hcoef:0≤|η| *(C+|η| *M^3)*(M^2+M*|ρ| +ρ^2):=by positivity
    have Hpow:t^5≤t^6:=by nlinarith [mul_nonneg (pow_nonneg htp.le 5) (show 0≤t-1 by linarith)]
    calc
      _ = C/t^5+(|η| *(C+|η| *M^3)*(M^2+M*|ρ| +ρ^2))/t^6:=by ring
      _ ≤ C/t^5+(|η| *(C+|η| *M^3)*(M^2+M*|ρ| +ρ^2))/t^5:=add_le_add_left (div_le_div_of_nonneg_left hcoef (pow_pos htp _) Hpow) _
      _ = _:=by ring
  rw [E,show u/t-(ρ/t-η*ρ^3/t^4)=(u-(ρ-η*ρ^3/t^3))/t by ring,abs_div,abs_of_pos htp]
  exact (div_le_div_of_nonneg_right Hbig htp.le).trans_eq (by ring)

#print axioms inverse_residual
end Hilbert18InverseResidual
