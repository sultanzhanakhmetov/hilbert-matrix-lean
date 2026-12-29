import Hilbert18SechTaylor
namespace Hilbert18EigenExpansionAlgebra
open Hilbert18SechTaylor Hilbert18EigenLipschitz
set_option maxHeartbeats 1000000

noncomputable def Kbound (ρ η C M:ℝ):ℝ:=
  3*Real.pi^7*M^6+Real.pi^3/2*(C*(M+|ρ| +|η| *|ρ| ^3)+η^2*ρ^6)+5*Real.pi^5/24*((C+|η| *|ρ| ^3)*(M+|ρ|)*(M^2+ρ^2))

theorem eigen_expand_algebra (T x ρ η C M:ℝ)(hT:1≤T)(hx:0≤x)(hM:0≤M)(hC:0≤C)
    (hb:T*x≤M)(hsmall:|Real.pi*x|≤1)
    (herr:|x-(ρ/T-η*ρ^3/T^4)|≤C/T^6):
    |eigen x-(Real.pi-Real.pi^3*ρ^2/(2*T^2)+5*Real.pi^5*ρ^4/(24*T^4)+Real.pi^3*η*ρ^4/T^5)|≤Kbound ρ η C M/T^6:=by
  have hp:0<T:=by linarith
  let s:=ρ/T-η*ρ^3/T^4
  let U:=|ρ| +|η| *|ρ| ^3
  let W:=M+U
  have hxM:x≤M/T:=(le_div_iff₀ hp).mpr (by linarith)
  have HT1:1≤T^3:=one_le_pow₀ hT
  have HT2:1≤T^2:=one_le_pow₀ hT
  have HT4:T≤T^4:=by nlinarith [mul_le_mul_of_nonneg_right HT1 hp.le]
  have HT6:T^4≤T^6:=by nlinarith [mul_le_mul_of_nonneg_right HT2 (show 0≤T^4 by positivity)]
  have HT7:T^6≤T^7:=by nlinarith [mul_le_mul_of_nonneg_right hT (show 0≤T^6 by positivity)]
  have HT8:T^6≤T^8:=by nlinarith [mul_le_mul_of_nonneg_right HT2 (show 0≤T^6 by positivity)]
  have Hs:|s|≤U/T:=by
    unfold s
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_div,abs_of_pos hp,abs_of_pos (pow_pos hp _),abs_mul,abs_pow]
    refine (add_le_add_left (div_le_div_of_nonneg_left (by positivity) hp HT4) _).trans_eq ?_
    unfold U
    ring
  have Hsum:|x+s|≤W/T:=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hx]
    exact (add_le_add hxM Hs).trans_eq (by unfold W;ring)
  have Hxs:|x^2-s^2|≤C*W/T^7:=by
    rw [show x^2-s^2=(x-s)*(x+s) by ring,abs_mul]
    exact (mul_le_mul herr Hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have Hsq:|x^2-(ρ^2/T^2-2*η*ρ^4/T^5)|≤(C*W+η^2*ρ^6)/T^6:=by
    rw [show x^2-(ρ^2/T^2-2*η*ρ^4/T^5)=(x^2-s^2)+η^2*ρ^6/T^8 by unfold s;ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (by positivity:0≤η^2*ρ^6/T^8)]
    have H1:=Hxs.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hp _) HT7)
    exact (add_le_add H1 (div_le_div_of_nonneg_left (by positivity) (pow_pos hp _) HT8)).trans_eq (by ring)
  let V:=C+|η| *|ρ| ^3
  have Hdiff:|x-ρ/T|≤V/T^4:=by
    rw [show x-ρ/T=(x-s)-η*ρ^3/T^4 by unfold s;ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_div,abs_mul,abs_pow,abs_of_pos (pow_pos hp _)]
    exact (add_le_add (herr.trans (div_le_div_of_nonneg_left hC (pow_pos hp _) HT6)) (le_refl _)).trans_eq (by unfold V;ring)
  have Hsum2:|x+ρ/T|≤(M+|ρ|)/T:=by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg hx,abs_div,abs_of_pos hp]
    exact (add_le_add hxM (le_refl _)).trans_eq (by ring)
  have Hsq2:|x^2-(ρ/T)^2|≤V*(M+|ρ|)/T^5:=by
    rw [show x^2-(ρ/T)^2=(x-ρ/T)*(x+ρ/T) by ring,abs_mul]
    exact (mul_le_mul Hdiff Hsum2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have Hsqsum:|x^2+(ρ/T)^2|≤(M^2+ρ^2)/T^2:=by
    rw [abs_of_nonneg (by positivity)]
    have HH:=pow_le_pow_left₀ hx hxM 2
    exact (add_le_add HH (le_refl _)).trans_eq (by ring)
  let B:=V*(M+|ρ|)*(M^2+ρ^2)
  have H4:|x^4-ρ^4/T^4|≤B/T^6:=by
    rw [show x^4-ρ^4/T^4=(x^2-(ρ/T)^2)*(x^2+(ρ/T)^2) by ring,abs_mul]
    refine ((mul_le_mul Hsq2 Hsqsum (abs_nonneg _) (by positivity)).trans_eq (show _=B/T^7 by unfold B;ring)).trans ?_
    exact div_le_div_of_nonneg_left (by unfold B V;positivity) (pow_pos hp _) HT7
  have Hx6:x^6≤M^6/T^6:=(pow_le_pow_left₀ hx hxM 6).trans_eq (by rw [div_pow])
  let K:=3*Real.pi^7*M^6+Real.pi^3/2*(C*W+η^2*ρ^6)+5*Real.pi^5/24*B
  have HK:K=Kbound ρ η C M:=by unfold K Kbound W U B V;ring
  rw [← HK]
  let P:=Real.pi-Real.pi^3*x^2/2+5*Real.pi^5*x^4/24
  let Q:=Real.pi-Real.pi^3*ρ^2/(2*T^2)+5*Real.pi^5*ρ^4/(24*T^4)+Real.pi^3*η*ρ^4/T^5
  change |eigen x-Q|≤K/T^6
  rw [show eigen x-Q=(eigen x-P)+(P-Q) by ring]
  refine (abs_add_le _ _).trans ?_
  have HP:|eigen x-P|≤3*Real.pi^7*M^6/T^6:=( (eigen_quartic x hsmall).trans (mul_le_mul_of_nonneg_left Hx6 (by positivity))).trans_eq (by ring)
  have HQ:|P-Q|≤(Real.pi^3/2*(C*W+η^2*ρ^6)+5*Real.pi^5/24*B)/T^6:=by
    rw [show P-Q= -(Real.pi^3/2)*(x^2-(ρ^2/T^2-2*η*ρ^4/T^5))+5*Real.pi^5/24*(x^4-ρ^4/T^4) by unfold P Q;ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_neg,abs_of_nonneg (by positivity :0≤Real.pi^3/2),abs_of_nonneg (by positivity :0≤5*Real.pi^5/24)]
    exact (add_le_add (mul_le_mul_of_nonneg_left Hsq (by positivity)) (mul_le_mul_of_nonneg_left H4 (by positivity))).trans_eq (by ring)
  exact (add_le_add HP HQ).trans_eq (by unfold K;ring)

#print axioms eigen_expand_algebra
end Hilbert18EigenExpansionAlgebra
