import HilbertHurwitzAtZero
import HilbertHurwitzDuplication
open Set Filter Complex Finset
open scoped Topology
namespace Hilbert18HurwitzExtended
open HilbertZetaPoleCleared HilbertHurwitzDuplication HilbertHurwitzAtZero HilbertWeightedMellinSeries
set_option maxHeartbeats 1500000

noncomputable def shift (q:ℝ):ℕ:=⌈q⌉₊-1
noncomputable def base (q:ℝ):ℝ:=q-(shift q:ℝ)
noncomputable def Z (q:ℝ)(s:ℂ):ℂ:=HZ (base q:UnitAddCircle) s-∑ j∈range (shift q),((base q+(j:ℝ):ℝ):ℂ)^(-s)

theorem base_bounds (q:ℝ) (hq:0<q):0<base q ∧ base q≤1 := by
  have H:1≤⌈q⌉₊:=Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hq).ne'
  have H1:=Nat.le_ceil q
  have H2:=Nat.ceil_lt_add_one hq.le
  unfold base shift
  rw [Nat.cast_sub H]
  push_cast
  constructor <;> linarith

theorem shift_add_one (q:ℝ)(hq:0<q):shift (q+1)=shift q+1:=by
  unfold shift
  rw [Nat.ceil_add_one hq.le]
  have H:=Nat.ceil_pos.mpr hq
  omega

theorem base_add_one (q:ℝ)(hq:0<q):base (q+1)=base q:=by
  unfold base
  rw [shift_add_one q hq]
  push_cast;ring

theorem Z_shift (q:ℝ)(hq:0<q)(s:ℂ):Z (q+1) s=Z q s-(q:ℂ)^(-s):=by
  unfold Z
  rw [shift_add_one q hq,base_add_one q hq,Finset.sum_range_succ]
  have E:base q+(shift q:ℝ)=q:=by unfold base;ring
  rw [E]
  ring

theorem Z_base (q:ℝ)(hq:0<q)(hq1:q≤1)(s:ℂ):Z q s=HZ (q:UnitAddCircle) s:=by
  have H:shift q=0:=by unfold shift;have HH:⌈q⌉₊=1:=(Nat.ceil_eq_iff (by norm_num)).mpr (by simpa using And.intro hq hq1);rw [HH] <;> norm_num
  unfold Z base
  rw [H]
  simp

theorem Z_shift_nat (q:ℝ)(hq:0<q)(m:ℕ)(s:ℂ):
    Z (q+m) s=Z q s-∑ j∈range m,((q+(j:ℝ):ℝ):ℂ)^(-s):=by
  induction m with
  | zero=>simp
  | succ m ih =>
    push_cast
    rw [show q+((m:ℝ)+1)=q+m+1 by ring,Z_shift _ (by positivity),ih,Finset.sum_range_succ]
    push_cast
    ring

theorem Z_series_real (q s:ℝ)(hq:0<q)(hs:1<s):Z q (s:ℂ)=(rS q s:ℂ):=by
  obtain ⟨h0,h1⟩:=base_bounds q hq
  have HE:base q+(shift q:ℝ)=q:=by unfold base;ring
  nth_rw 1 [← HE]
  rw [Z_shift_nat _ h0,Z_base _ h0 h1,← rS_eq _ _ h0 h1 hs]
  have H:= (power_summable (base q) s h0 hs).sum_add_tsum_nat_add (shift q)
  have H1:(fun n:ℕ=>(base q+((n+shift q:ℕ):ℝ))^(-s))=fun n:ℕ=>(q+(n:ℝ))^(-s):=by
    funext n;congr 1;push_cast;linarith [HE]
  rw [H1] at H
  have HC:=congrArg (fun x:ℝ=>(x:ℂ)) H
  push_cast at HC
  have Hpow(j:ℕ):(((base q+(j:ℝ))^(-s):ℝ):ℂ)=((base q+(j:ℝ):ℝ):ℂ)^(-(s:ℂ)):=by
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast;ring
  simp_rw [Hpow] at HC
  push_cast at HC
  unfold rS
  push_cast
  simp_rw [Hpow]
  push_cast
  linear_combination -HC

theorem Z_derivative_zero (q:ℝ)(hq:0<q):
    HasDerivAt (Z q) ((Real.log (Real.Gamma q):ℂ)-(Real.log (2*Real.pi):ℂ)/2) 0:=by
  obtain ⟨hb,hb1⟩:=base_bounds q hq
  let r:=base q
  let m:=shift q
  have Hq:r+(m:ℝ)=q:=by dsimp [r,m,base];ring
  have HG (n:ℕ):Real.log (Real.Gamma (r+n))=Real.log (Real.Gamma r)+∑ j∈range n,Real.log (r+(j:ℝ)):=by
    induction n with
    | zero=>simp
    | succ n ih =>
      push_cast
      rw [show r+((n:ℝ)+1)=r+n+1 by ring,Real.Gamma_add_one (by positivity),Real.log_mul (by positivity) (Real.Gamma_pos_of_pos (by positivity)).ne',ih,Finset.sum_range_succ]
      ring
  have Hder(j:ℕ):HasDerivAt (fun s:ℂ=>((r+(j:ℝ):ℝ):ℂ)^(-s)) (-(Real.log (r+(j:ℝ)):ℂ)) 0:=by
    have Hc:((r+(j:ℝ):ℝ):ℂ)≠0:=by exact_mod_cast (show 0<r+(j:ℝ) by positivity).ne'
    have H:HasDerivAt (fun s:ℂ=>((r+(j:ℝ):ℝ):ℂ)^s) (Complex.log ((r+(j:ℝ):ℝ):ℂ)) 0:=by simpa using (hasStrictDerivAt_const_cpow (x:=((r+(j:ℝ):ℝ):ℂ)) (y:=(0:ℂ)) (Or.inl Hc)).hasDerivAt
    have Hneg:HasDerivAt (fun s:ℂ=>-s) (-1) 0:=(hasDerivAt_id (0:ℂ)).neg
    have H0:HasDerivAt (fun s:ℂ=>((r+(j:ℝ):ℝ):ℂ)^s) (Complex.log ((r+(j:ℝ):ℝ):ℂ)) ((fun s:ℂ=>-s) 0):=by simpa using H
    have HH:=H0.comp 0 Hneg
    have Hlog := Complex.ofReal_log (show 0≤r+(j:ℝ) by positivity)
    rw [Hlog]
    simpa [Function.comp_def] using HH
  have H:= (hurwitz_derivative_zero r hb hb1).sub (HasDerivAt.fun_sum (u:=range m) (fun j _=>Hder j))
  change HasDerivAt (Z q) _ 0 at H
  convert H using 1
  have HGm:=HG m
  rw [Hq] at HGm
  rw [HGm]
  push_cast
  simp [sum_neg_distrib]
  ring

#print axioms base_bounds
#print axioms shift_add_one
#print axioms base_add_one
#print axioms Z_shift
#print axioms Z_base
#print axioms Z_shift_nat
#print axioms Z_series_real
#print axioms Z_derivative_zero
end Hilbert18HurwitzExtended
