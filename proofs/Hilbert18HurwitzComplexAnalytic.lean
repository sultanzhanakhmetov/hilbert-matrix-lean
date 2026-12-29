import Hilbert18HurwitzComplexNear
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Hilbert18HurwitzComplexAnalytic
open Hilbert18HurwitzComplexKernel Hilbert18HurwitzComplexNear
set_option maxHeartbeats 1000000

noncomputable def I1(q:ℂ):ℂ:=∫ t in Ioi (0:ℝ),R1 q t/(t:ℂ)
noncomputable def I2(q:ℂ):ℂ:=∫ t in Ioi (0:ℝ),R2 q t/(t:ℂ)^2
noncomputable def LG(q:ℂ):ℂ:=I1 q+(Real.eulerMascheroniConstant:ℂ)*u0 q
noncomputable def LB(q:ℂ):ℂ:=(q-1)*LG q+I2 q-u0 q-(1-(Real.eulerMascheroniConstant:ℂ))*u1 q

theorem tail_bounds(q:ℂ)(c t:ℝ)(hc:0<c)(hc1:c≤1)(hq:c≤q.re)(ht:1≤t):
    ‖R1 q t/(t:ℂ)‖≤2/den 1*Real.exp (-c*t) ∧
    ‖R2 q t/(t:ℂ)^2‖≤2/den 1*Real.exp (-c*t) ∧
    ‖R1D q t/(t:ℂ)‖≤2/den 1*Real.exp (-c*t) ∧
    ‖R2D q t/(t:ℂ)^2‖≤2/den 1*Real.exp (-c*t):=by
  have hp:0<t:=by linarith
  have hd:0<den 1:=den_pos 1 (by norm_num)
  have Hden:den 1≤den t:=by unfold den;gcongr
  have Hq:‖Complex.exp (-q*t)‖≤Real.exp (-c*t):=by
    rw [Complex.norm_exp,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hq hp.le])
  have He:‖(Real.exp (-t):ℂ)‖≤Real.exp (-c*t):=by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hc1 hp.le])
  have Hf:‖F q t‖≤2/den 1*Real.exp (-c*t):=by
    unfold F
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos t hp)]
    refine ((div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add Hq He)) (den_pos t hp).le).trans (div_le_div_of_nonneg_left (by positivity) hd Hden)).trans_eq (by ring)
  have Hfd:‖FD q t‖≤t*(2/den 1*Real.exp (-c*t)):=by
    unfold FD
    rw [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (den_pos t hp)]
    refine ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hq hp.le) (den_pos t hp).le).trans (div_le_div_of_nonneg_left (by positivity) hd Hden)).trans ?_
    have HH:0≤t*(Real.exp (-c*t)/den 1):=by positivity
    calc
      t*Real.exp (-c*t)/den 1 = t*(Real.exp (-c*t)/den 1):=by ring
      _ ≤ t*(Real.exp (-c*t)/den 1)+t*(Real.exp (-c*t)/den 1):=by linarith only [HH]
      _=t*(2/den 1*Real.exp (-c*t)):=by ring
  simp only [R1,R2,R1D,R2D,if_neg (not_lt_of_ge ht),sub_zero,add_zero,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
  refine ⟨(div_le_self (norm_nonneg _) ht).trans Hf,(div_le_self (norm_nonneg _) (one_le_pow₀ ht)).trans Hf,?_,?_⟩
  · exact (div_le_iff₀ hp).mpr (Hfd.trans_eq (by ring))
  · apply (div_le_iff₀ (sq_pos_of_pos hp)).mpr
    exact Hfd.trans (by nlinarith [mul_le_mul_of_nonneg_right ht (show 0≤t*(2/den 1*Real.exp (-c*t)) by positivity)])

theorem locally_dominated(q:ℂ)(hq:0<q.re):
    ∃ c R C:ℝ,0<c ∧ c≤1 ∧ 0≤R ∧ 0≤C ∧
    ∀ᶠ p in 𝓝 q,∀ t>0,
     ‖R1 p t/(t:ℂ)‖≤(if t<1 then C else 2/den 1*Real.exp (-c*t)) ∧
     ‖R2 p t/(t:ℂ)^2‖≤(if t<1 then C else 2/den 1*Real.exp (-c*t)) ∧
     ‖R1D p t/(t:ℂ)‖≤(if t<1 then C else 2/den 1*Real.exp (-c*t)) ∧
     ‖R2D p t/(t:ℂ)^2‖≤(if t<1 then C else 2/den 1*Real.exp (-c*t)):=by
  let c:=min (q.re/2) 1
  let R:=‖q‖+1
  let A:=R^2*Real.exp R+R*Real.exp 1
  let B:=R^3*Real.exp R+R*Real.exp 1+(R^2+R)/2*Real.exp 1
  let D:=R*Real.exp R+Real.exp 1
  let E:=R^2*Real.exp R+Real.exp 1+(R+1/2)*Real.exp 1
  let C:=(A+B+D+E)*Real.exp 1
  have hc:0<c:=lt_min (by positivity) zero_lt_one
  have hc1:c≤1:=min_le_right _ _
  have hcq:c<q.re:=(min_le_left _ _).trans_lt (by linarith)
  refine ⟨c,R,C,hc,hc1,by dsimp [R];positivity,by dsimp [C,A,B,D,E,R];positivity,?_⟩
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hcq),continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖q‖<R by dsimp [R];linarith))] with p hp hpR
  intro t ht
  change c<p.re at hp
  change ‖p‖<R at hpR
  by_cases ht1:t<1
  · simp only [if_pos ht1]
    obtain ⟨H1,H2,H3,H4⟩:=numerator_norm p R t (by dsimp [R];positivity) hpR.le ht ht1
    have H1':‖R1 p t/(t:ℂ)^1‖≤A*Real.exp 1:=divide_near _ _ _ _ ht ht1 (by dsimp [A,R];positivity) (by simpa [A] using H1)
    rw [pow_one] at H1'
    have H2':‖R2 p t/(t:ℂ)^2‖≤B*Real.exp 1:=divide_near _ _ _ _ ht ht1 (by dsimp [B,R];positivity) (by simpa [B] using H2)
    have H3':‖R1D p t/(t:ℂ)^1‖≤D*Real.exp 1:=divide_near _ _ _ _ ht ht1 (by dsimp [D,R];positivity) (by simpa [D] using H3)
    rw [pow_one] at H3'
    have H4':‖R2D p t/(t:ℂ)^2‖≤E*Real.exp 1:=divide_near _ _ _ _ ht ht1 (by dsimp [E,R];positivity) (by simpa [E] using H4)
    have hA:0≤A:=by dsimp [A,R];positivity
    have hB:0≤B:=by dsimp [B,R];positivity
    have hD:0≤D:=by dsimp [D,R];positivity
    have hE:0≤E:=by dsimp [E,R];positivity
    refine ⟨H1'.trans ?_,H2'.trans ?_,H3'.trans ?_,H4'.trans ?_⟩ <;> dsimp [C] <;> gcongr <;> linarith only [hA,hB,hD,hE]
  · simp only [if_neg ht1]
    exact tail_bounds p c t hc hc1 hp.le (le_of_not_gt ht1)

#print axioms tail_bounds
#print axioms locally_dominated
end Hilbert18HurwitzComplexAnalytic
