import HilbertAmplitudeSimplify
open Complex
namespace HilbertAmplitudeScalar
open HilbertStatement PositiveHilbertFactor HilbertAmplitudeSimplify DualHahnMass
set_option maxHeartbeats 1000000

theorem scalar (a:ℝ) (ha:0<a) :
    (a^2+1/4)/hY a (a^2) * Real.sqrt (hX a a) *
    ‖Gamma (1/2+(a:ℂ)*I)‖⁻¹ * (Real.sqrt (a^2+1/4))⁻¹ =
    Real.sqrt (2*a*Real.cosh (Real.pi*a)/HilbertStatement.tanh (Real.pi*a))/Real.pi := by
  let K:=a^2+1/4
  let h:=hX a a
  let b:=Real.cosh (Real.pi*a)
  let t:=HilbertStatement.tanh (Real.pi*a)
  let g:=‖Gamma (1/2+(a:ℂ)*I)‖
  have hK:0<K:=by dsimp [K];positivity
  have hh:0<h:=hX_pos a a
  have hb:0<b:=Real.cosh_pos _
  have ht:0<t:=div_pos (Real.sinh_pos_iff.mpr (mul_pos Real.pi_pos ha)) hb
  have hg2:g^2=Real.pi/b:=gamma_half_norm_sq a
  have hg:0<g:=by have H:0<Real.pi/b:=div_pos Real.pi_pos hb; nlinarith [norm_nonneg (Gamma (1/2+(a:ℂ)*I))]
  have he:hY a (a^2)=h:=by unfold hY h;rw [Real.sqrt_sq ha.le]
  have he':h=Real.pi*K*t/(2*a):=he.symm.trans (h_at_a a ha)
  rw [he]
  change K/h*Real.sqrt h*g⁻¹*(Real.sqrt K)⁻¹=Real.sqrt (2*a*b/t)/Real.pi
  have H1:0<Real.sqrt h:=Real.sqrt_pos.2 hh
  have H2:0<Real.sqrt K:=Real.sqrt_pos.2 hK
  have H3:0<Real.sqrt (2*a*b/t):=Real.sqrt_pos.2 (by positivity)
  have H4:0<K/h*Real.sqrt h*g⁻¹*(Real.sqrt K)⁻¹:=by positivity
  have H5:0<Real.sqrt (2*a*b/t)/Real.pi:=by positivity
  have Eq:(K/h*Real.sqrt h*g⁻¹*(Real.sqrt K)⁻¹)^2=(Real.sqrt (2*a*b/t)/Real.pi)^2:=by
    rw [mul_pow,mul_pow,mul_pow,inv_pow,inv_pow,div_pow,div_pow,
      Real.sq_sqrt hh.le,Real.sq_sqrt hK.le,Real.sq_sqrt (by positivity:0≤2*a*b/t),hg2]
    rw [he']
    field_simp [ha.ne',hb.ne',ht.ne',hK.ne',Real.pi_ne_zero]
    <;> ring
  nlinarith

#print axioms scalar
end HilbertAmplitudeScalar
