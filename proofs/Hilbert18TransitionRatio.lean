import Hilbert18TransitionUnscaled
open Set Filter
open scoped Topology
namespace Hilbert18TransitionRatio
open Hilbert18TransitionUnscaled Hilbert18CriticalData Hilbert18AmplitudeContinuous HilbertStatement HilbertTailFinal
set_option maxHeartbeats 800000

noncomputable def f (α x:ℝ):ℝ:=if α=1/2 then Real.cos x else Real.sinc x

theorem f_bound (α x:ℝ):|f α x|≤1:=by
  unfold f
  split_ifs
  · exact Real.abs_cos_le_one _
  · exact Real.abs_sinc_le_one x

theorem target_factor (α L a:ℝ)(hL:0<L+ell α):
    target α L a=2*K α*(L+ell α)^(p α)*f α (a*(L+ell α)):=by
  unfold target K p f
  split_ifs <;> simp only [Real.rpow_zero,Real.rpow_one] <;> ring

theorem ratio_error (U V T F e δ:ℝ)(hT:0<T)(hδ:0≤δ)(hδ1:δ≤1/2)
    (hV:|V/T-1|≤δ)(hU:|U-T*F|≤e)(hF:|F|≤1):
    |U/V-F|≤2*(e/T+δ):=by
  have hV0:V/T≥1-δ:=by linarith [(abs_le.mp hV).1]
  have hVpos:0<V:=by
    have H:0<V/T:=by linarith
    have H':0*T<V:=(lt_div_iff₀ hT).mp H
    simpa using H'
  have hVge:T/2≤V:=by
    have HH:1/2≤V/T:=by linarith
    have H:= (le_div_iff₀ hT).mp HH
    linarith
  have HV:|V-T|≤T*δ:=by
    rw [div_sub_one hT.ne',abs_div,abs_of_pos hT] at hV
    exact (div_le_iff₀ hT).mp hV |>.trans_eq (by ring)
  have HE:|U-V*F|≤e+T*δ:=by
    rw [show U-V*F=(U-T*F)+(T-V)*F by ring]
    refine (abs_add_le _ _).trans (add_le_add hU ?_)
    rw [abs_mul,abs_sub_comm]
    exact (mul_le_mul HV hF (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show U/V-F=(U-V*F)/V by field_simp [hVpos.ne'],abs_div,abs_of_pos hVpos]
  refine (div_le_div_of_nonneg_right HE hVpos.le).trans ?_
  have hp:0≤e+T*δ:=add_nonneg ((abs_nonneg _).trans hU) (by positivity)
  exact (div_le_div_of_nonneg_left hp (by positivity) hVge).trans_eq (by field_simp [hT.ne'])

#print axioms f_bound
#print axioms target_factor
#print axioms ratio_error
end Hilbert18TransitionRatio
