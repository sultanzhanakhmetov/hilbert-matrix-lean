import Hilbert18BarnesTerms
import Hilbert18BarnesMellin
open Set Filter MeasureTheory Asymptotics Finset
open scoped Topology
namespace Hilbert18BarnesTail
open Hilbert18BarnesTerms Hilbert18BarnesKernel Hilbert18BarnesMellin HilbertMellinScaleReal
set_option maxHeartbeats 1800000
noncomputable def eta (d:ℝ):ℝ:=min (min d (2-d)) (1/2)

theorem eta_pos (d:ℝ)(hd:0<d)(hd2:d<2):0<eta d:=by unfold eta; exact lt_min (lt_min hd (by linarith)) (by norm_num)

theorem eta_le (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(i:Fin 26):
    eta d≤(terms d b i).2:=by
  have H1:eta d≤d:=(min_le_left _ _).trans (min_le_left _ _)
  have H2:eta d≤2-d:=(min_le_left _ _).trans (min_le_right _ _)
  have H3:eta d≤1/2:=min_le_right _ _
  fin_cases i <;> simp [terms] <;> linarith

noncomputable def Ctail (d b:ℝ):ℝ:=(∑ i:Fin 26,|(terms d b i).1|)/(1-Real.exp (-2))^2

theorem F_tail (d b t:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(ht:1≤t):
    |F d b t|≤Ctail d b *Real.exp (-eta d*t):=by
  have hδ:0<1-Real.exp (-2):=sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  have hδt:1-Real.exp (-2)≤1-Real.exp (-2*t):=by gcongr;linarith
  have Hδ:0<(1-Real.exp (-2*t))^2:=pow_pos (hδ.trans_le hδt) _
  rw [F_terms]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i:Fin 26,|(terms d b i).1| *Real.exp (-eta d*t)/(1-Real.exp (-2))^2:=by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_div,abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos Hδ]
      have Hexp:Real.exp (-(terms d b i).2*t)≤Real.exp (-eta d*t):=by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right (eta_le d b hd hd2 hb i) (show 0≤t by linarith)]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hexp (abs_nonneg _)) Hδ.le).trans
      exact div_le_div_of_nonneg_left (by positivity) (pow_pos hδ _) (pow_le_pow_left₀ hδ.le hδt 2)
    _ = _:=by
      unfold Ctail
      simp_rw [← Finset.sum_div,← Finset.sum_mul]
      ring

theorem F_integrable (d b s:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b)(hs:2<s):
    IntegrableOn (fun t=>t^(s-1)*F d b t) (Ioi 0):=by
  let q:=fun i:Fin 26=>(terms d b i).2/2
  let c:=fun i:Fin 26=>(terms d b i).1
  have hq(i:Fin 26):0<q i:=div_pos (exponents_pos d b hd hd2 hb i) (by norm_num)
  have H(i:Fin 26):IntegrableOn (fun t=>c i*(t^(s-1)*U (q i) (2*t))) (Ioi 0):=
    (integrable_scale _ s 2 (by norm_num) (U_integrable _ s (hq i) hs)).const_mul _
  have E(t:ℝ):t^(s-1)*F d b t=∑ i:Fin 26,c i*(t^(s-1)*U (q i) (2*t)):=by
    rw [F_terms,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold U q c
    rw [show -((terms d b i).2/2)*(2*t)=-(terms d b i).2*t by ring,show -(2*t)=-2*t by ring]
    ring
  simp_rw [E]
  exact integrable_finset_sum _ (fun i _=>H i)

#print axioms eta_pos
#print axioms eta_le
#print axioms F_tail
#print axioms F_integrable
end Hilbert18BarnesTail
