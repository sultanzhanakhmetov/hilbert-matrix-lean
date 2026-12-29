import Hilbert18PhaseKernel
import Hilbert18GammaBranch
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
open Complex Filter Set MeasureTheory Finset
open scoped Topology
namespace Hilbert18PhaseGammaRatio
open Hilbert18PhaseKernel Hilbert18GammaBranch Hilbert18GammaPhase Hilbert18Statement
set_option maxHeartbeats 1500000

noncomputable def unit (z:ℂ):ℂ:=z/(‖z‖:ℂ)

theorem unit_mul (z w:ℂ):unit (z*w)=unit z*unit w:=by unfold unit;rw [norm_mul,ofReal_mul];ring

theorem unit_div (z w:ℂ):unit (z/w)=unit z/unit w:=by unfold unit;rw [norm_div,ofReal_div];ring

theorem unit_pos (r:ℝ) (hr:0<r):unit (r:ℂ)=1:=by unfold unit;rw [norm_real,Real.norm_eq_abs,abs_of_pos hr];exact div_self (by exact_mod_cast hr.ne')

theorem unit_cont (z:ℂ) (hz:z≠0):ContinuousAt unit z:=by unfold unit;exact continuousAt_id.div (continuous_ofReal.comp continuous_norm).continuousAt (by exact_mod_cast norm_ne_zero_iff.mpr hz)

theorem unit_line (u a:ℝ) (hu:0<u):unit ((u:ℂ)+(a:ℂ)*I)=exp ((Real.arctan (a/u):ℂ)*I) := by
  let R:=Real.sqrt (u^2+a^2)
  have hR:0<R:=Real.sqrt_pos.2 (by positivity)
  have Hnorm:‖(u:ℂ)+(a:ℂ)*I‖=R:=by rw [Complex.norm_def,normSq_apply]; simp [R,pow_two]
  have Hsqrt:Real.sqrt (1+(a/u)^2)=R/u:=by
    rw [show 1+(a/u)^2=(u^2+a^2)/u^2 by field_simp [hu.ne'] <;> ring,Real.sqrt_div (by positivity),Real.sqrt_sq hu.le]
  unfold unit
  rw [Hnorm,exp_mul_I,← ofReal_cos,← ofReal_sin,Real.cos_arctan,Real.sin_arctan,Hsqrt]
  apply Complex.ext <;> simp [Complex.div_re,Complex.div_im,normSq_apply] <;> field_simp [hR.ne',hu.ne'] <;> ring

theorem unit_gamma (u a:ℝ) (hu:0<u):unit (Gamma ((u:ℂ)+(a:ℂ)*I))=exp ((gammaPhase u a:ℂ)*I) := by
  rw [← log_exponential u a hu]
  unfold unit
  rw [Complex.norm_exp,ofReal_exp,← Complex.exp_sub]
  congr 1
  rw [← log_im_eq u a hu]
  apply Complex.ext <;> simp

theorem unit_prod {s:Finset ℕ} (f:ℕ→ℂ) : unit (∏ n∈s,f n)=∏ n∈s,unit (f n) := by
  induction s using Finset.induction_on with
  | empty=>simp [unit]
  | insert n s hn ih=>rw [prod_insert hn,prod_insert hn,unit_mul,ih]

theorem ratio_seq (a:ℝ) (N:ℕ) (hN:0<N) :
    unit (GammaSeq (1+(a:ℂ)*I) N/GammaSeq (3/2+(a:ℂ)*I) N)=
    exp ((((∑ n∈range (N+1), (Real.arctan (a/(3/2+(n:ℝ)))-Real.arctan (a/(1+(n:ℝ))))):ℝ):ℂ)*I) := by
  let z:ℂ:=1+(a:ℂ)*I
  let w:ℂ:=3/2+(a:ℂ)*I
  have hn:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
  have hfact:(N.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero N
  have hz(k:ℕ):z+k≠0:=by intro h;have H:=congrArg Complex.re h;dsimp [z] at H;simp at H;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hw(k:ℕ):w+k≠0:=by intro h;have H:=congrArg Complex.re h;dsimp [w] at H;simp at H;linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hpz:∏ j∈range (N+1),(z+j)≠0:=prod_ne_zero_iff.mpr (fun j _=>hz j)
  have hpw:∏ j∈range (N+1),(w+j)≠0:=prod_ne_zero_iff.mpr (fun j _=>hw j)
  have E:GammaSeq z N/GammaSeq w N=(N:ℂ)^(z-w)*(∏ j∈range (N+1),(w+j))/(∏ j∈range (N+1),(z+j)):=by
    rw [GammaSeq,GammaSeq,Complex.cpow_sub _ _ hn]
    field_simp [hn,hfact,hpz,hpw,Complex.cpow_ne_zero_iff.mpr (Or.inl hn)]
  change unit (GammaSeq z N/GammaSeq w N)=_
  rw [E,unit_div,unit_mul,show z-w=(-1/2:ℂ) by dsimp [z,w];ring]
  have Hpow:(N:ℂ)^(-1/2:ℂ)=((Real.rpow (N:ℝ) (-1/2:ℝ)):ℂ):=by
    have H:=Complex.ofReal_cpow (x:=(N:ℝ)) (y:=(-1/2:ℝ)) (by positivity)
    simpa using H.symm
  rw [Hpow,unit_pos (Real.rpow (N:ℝ) (-1/2:ℝ)) (Real.rpow_pos_of_pos (by exact_mod_cast hN) _),one_mul,unit_prod,unit_prod]
  rw [← Finset.prod_div_distrib]
  have Hterm(n:ℕ):unit (w+n)/unit (z+n)=exp (((Real.arctan (a/(3/2+(n:ℝ)))-Real.arctan (a/(1+(n:ℝ))):ℝ):ℂ)*I):=by
    have E1:w+n=(((3/2+(n:ℝ)):ℝ):ℂ)+(a:ℂ)*I:=by dsimp [w];push_cast;ring
    have E2:z+n=(((1+(n:ℝ)):ℝ):ℂ)+(a:ℂ)*I:=by dsimp [z];push_cast;ring
    rw [E1,E2,unit_line _ _ (by positivity),unit_line _ _ (by positivity),← Complex.exp_sub]
    congr 1
    push_cast;ring
  simp_rw [Hterm,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum]

theorem integral_phase_exponential (a:ℝ):
    exp ((((∫ t in Ioi (0:ℝ),kernel a t):ℝ):ℂ)*I)=exp (((gammaPhase 1 a-gammaPhase (3/2) a:ℝ):ℂ)*I) := by
  have H1:=partial_limit a
  have HC:Continuous (fun x:ℝ=>exp ((x:ℂ)*I)):=by fun_prop
  have HL:= HC.continuousAt.tendsto.comp H1
  have Hz:Gamma (1+(a:ℂ)*I)≠0:=Gamma_ne_zero_of_re_pos (by simp)
  have Hw:Gamma (3/2+(a:ℂ)*I)≠0:=Gamma_ne_zero_of_re_pos (by norm_num)
  have H2 := (GammaSeq_tendsto_Gamma (1+(a:ℂ)*I)).div (GammaSeq_tendsto_Gamma (3/2+(a:ℂ)*I)) Hw
  have H3 := (unit_cont _ (div_ne_zero Hz Hw)).tendsto.comp H2
  have HH := H3.congr' (by filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn;exact ratio_seq a n hn)
  have HE:=tendsto_nhds_unique HL HH
  rw [HE,unit_div]
  have Hga:=unit_gamma 1 a (by norm_num)
  have Hgb:=unit_gamma (3/2) a (by norm_num)
  push_cast at Hga Hgb
  rw [Hga,Hgb,← exp_sub]
  congr 1
  push_cast;ring

#print axioms unit_mul
#print axioms unit_div
#print axioms unit_pos
#print axioms unit_cont
#print axioms unit_line
#print axioms unit_gamma
#print axioms unit_prod
#print axioms ratio_seq
#print axioms integral_phase_exponential
end Hilbert18PhaseGammaRatio
