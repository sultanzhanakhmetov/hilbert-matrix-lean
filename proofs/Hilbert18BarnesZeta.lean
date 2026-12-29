import Hilbert18BarnesReal
import Hilbert18BarnesTerms
open Complex Set Filter Finset
open scoped Topology
namespace Hilbert18BarnesZeta
open Hilbert18BarnesTerms Hilbert18HurwitzExtended HilbertZetaPoleCleared
set_option maxHeartbeats 1500000

noncomputable def Zc (q:ℝ)(s:ℂ):ℂ :=
  cleared (base q:UnitAddCircle) s-(s-1)*∑ j∈range (shift q),((base q+(j:ℝ):ℝ):ℂ)^(-s)

theorem Zc_eq (q:ℝ)(s:ℂ)(hs:s≠1):Zc q s=(s-1)*Z q s:=by
  unfold Zc Z
  rw [cleared_eq _ hs]
  ring

theorem Zc_diff (q:ℝ)(hq:0<q):Differentiable ℂ (Zc q):=by
  unfold Zc
  have hb:0<base q:=(base_bounds q hq).1
  have H(j:ℕ):Differentiable ℂ (fun s:ℂ=>((base q+(j:ℝ):ℝ):ℂ)^(-s)):=by
    have Hc:((base q+(j:ℝ):ℝ):ℂ)≠0:=by exact_mod_cast (show 0<base q+(j:ℝ) by positivity).ne'
    intro s
    have HH:HasDerivAt (fun z:ℂ=>((base q+(j:ℝ):ℝ):ℂ)^z) _ ((fun z:ℂ=>-z) s):=(hasStrictDerivAt_const_cpow (x:=((base q+(j:ℝ):ℝ):ℂ)) (y:=-s) (Or.inl Hc)).hasDerivAt
    exact (HH.comp s ((hasDerivAt_id s).neg)).differentiableAt
  have Hsum:Differentiable ℂ (fun s:ℂ=>∑ j∈range (shift q),((base q+(j:ℝ):ℝ):ℂ)^(-s)):=Differentiable.fun_sum (fun j _=>H j)
  exact (cleared_diff _).sub ((differentiable_id.sub_const 1).mul Hsum)

noncomputable def EqTerm (q:ℝ)(s:ℂ):ℂ:=Z q (s-1)+(1-(q:ℂ))*Z q s
noncomputable def E (d b:ℝ)(s:ℂ):ℂ:=(2:ℂ)^(-s)*∑ i:Fin 26,((terms d b i).1:ℂ)*EqTerm ((terms d b i).2/2) s
noncomputable def P (s:ℂ):ℂ:=(s-1)*(s-2)
noncomputable def CTerm (q:ℝ)(s:ℂ):ℂ:=(s-1)*Zc q (s-1)+(1-(q:ℂ))*(s-2)*Zc q s
noncomputable def CE (d b:ℝ)(s:ℂ):ℂ:=(2:ℂ)^(-s)*∑ i:Fin 26,((terms d b i).1:ℂ)*CTerm ((terms d b i).2/2) s

theorem CE_eq (d b:ℝ)(s:ℂ)(h1:s≠1)(h2:s≠2):CE d b s=P s*E d b s:=by
  have h3:s-1≠1:=by intro h;apply h2;linear_combination h
  unfold CE P E
  rw [mul_left_comm ( (s-1)*(s-2))]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold CTerm EqTerm
  rw [Zc_eq _ _ h3,Zc_eq _ _ h1]
  ring

theorem CE_diff (d b:ℝ)(hd:0<d)(hd2:d<2)(hb:0≤b):Differentiable ℂ (CE d b):=by
  unfold CE
  have Hq(i:Fin 26):0<(terms d b i).2/2:=div_pos (exponents_pos d b hd hd2 hb i) (by norm_num)
  have H(i:Fin 26):Differentiable ℂ (CTerm ((terms d b i).2/2)):=by
    unfold CTerm
    have H1:= (Zc_diff _ (Hq i)).comp (differentiable_id.sub_const 1)
    have H2:=Zc_diff _ (Hq i)
    fun_prop
  have Hsum:Differentiable ℂ (fun s:ℂ=>∑ i:Fin 26,((terms d b i).1:ℂ)*CTerm ((terms d b i).2/2) s):=Differentiable.fun_sum (fun i _=> (H i).const_mul _)
  have Hpow:Differentiable ℂ (fun s:ℂ=>(2:ℂ)^(-s)):=(differentiable_const_cpow_of_neZero _).comp differentiable_id.neg
  exact Hpow.mul Hsum

#print axioms Zc_eq
#print axioms Zc_diff
#print axioms CE_eq
#print axioms CE_diff
end Hilbert18BarnesZeta
