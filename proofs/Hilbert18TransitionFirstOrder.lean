import Hilbert18TransitionTaylor
import Hilbert18TransitionEffective
open Set Filter
open scoped Topology
namespace Hilbert18TransitionFirstOrder
open Hilbert18TransitionTaylor Hilbert18TransitionEffective Hilbert18TransitionRatio Hilbert18CriticalData HilbertStatement HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1100000

theorem dterm_bound (α x X:ℝ)(hx:0≤x)(hxX:x≤X):|dterm α x|≤X+2:=by
  unfold dterm
  split_ifs
  · rw [abs_mul,abs_neg,abs_of_nonneg hx]
    exact (mul_le_of_le_one_right hx (Real.abs_sin_le_one _)).trans (by linarith)
  · have H:=abs_sub (Real.cos x) (Real.sinc x)
    exact H.trans (by linarith [Real.abs_cos_le_one x,Real.abs_sinc_le_one x])

theorem f_shift (α X e:ℝ)(hX:0≤X):
    ∃ M≥0,∀ L:ℝ,0<L→|e|≤L→∀ x∈Icc 0 X,
    |f α (x*(1+e/L))-f α x-e/L*dterm α x|≤M/L^2:=by
  obtain ⟨M,hM,HM⟩:=f_taylor α (2*X) (by positivity)
  refine ⟨M*e^2*X^2,by positivity,?_⟩
  intro L hL he x hx
  let y:=x*(1+e/L)
  have he2:|e/L|≤1:=by rw [abs_div,abs_of_pos hL];exact (div_le_one hL).mpr he
  have he3:=abs_le.mp he2
  have hy0:0≤y:=mul_nonneg hx.1 (by linarith [he3.1])
  have hy1:y≤2*X:=by
    dsimp [y]
    calc
      _ ≤ x*2:=mul_le_mul_of_nonneg_left (by linarith [he3.2]) hx.1
      _ ≤ _:=by linarith [hx.2]
  have HT:=HM x ⟨by linarith [hx.1],by linarith [hx.2]⟩ y ⟨by linarith,hy1⟩
  have E:deriv (f α) x*(y-x)=e/L*dterm α x:=by
    rw [← dterm_eq]
    dsimp [y]
    ring
  rw [E] at HT
  refine HT.trans ?_
  have Hsq:x^2≤X^2:=pow_le_pow_left₀ hx.1 hx.2 2
  calc
    _ = (M*e^2)*x^2/L^2:=by dsimp [y];ring
    _ ≤ _:=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left Hsq (by positivity)) (sq_nonneg L)

theorem restore_exp_bound (F d z R ε:ℝ)(hz:0≤z)(hz1:z≤1)(hF:|F|≤1)(hε:0≤ε)
    (hR:|Real.exp (-z)*R-F-d|≤ε):
    |R-F-z*F-d|≤Real.exp 1*ε+z^2+2*z*|d|:=by
  have HR:R=Real.exp z*(Real.exp (-z)*R):=by rw [← mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]
  rw [HR]
  have E:Real.exp z*(Real.exp (-z)*R)-F-z*F-d =
    Real.exp z*(Real.exp (-z)*R-F-d)+(Real.exp z-1-z)*F+(Real.exp z-1)*d:=by ring
  rw [E]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) (le_refl _)).trans ?_
  simp only [abs_mul,abs_of_pos (Real.exp_pos _)]
  have H1:=mul_le_mul (Real.exp_le_exp.mpr hz1) hR (abs_nonneg _) (Real.exp_nonneg 1)
  have Hzabs:|z|≤1:=by rwa [abs_of_nonneg hz]
  have H2:=mul_le_mul (Real.abs_exp_sub_one_sub_id_le Hzabs) hF (abs_nonneg _) (sq_nonneg z)
  have H3:=mul_le_mul_of_nonneg_right (Real.abs_exp_sub_one_le Hzabs) (abs_nonneg d)
  rw [abs_of_nonneg hz] at H3
  linarith

theorem first_order (α X:ℝ)(hα:1/2≤α)(hX:0≤X):
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ x∈Icc 0 X,
    let N:=anchor α n
    let L:=Real.log N
    let a:=x/L
    |detHilbert n α (Real.cosh (Real.pi*a))/detHilbert n α 1-
      f α x-(x^2*f α x/2+ell α*dterm α x)/L|≤C/L^2:=by
  obtain ⟨B,hB,HB⟩:=effective_bound α (2*X) hα (by positivity)
  obtain ⟨M,hM,HM⟩:=f_shift α X (ell α) hX
  let C:=Real.exp 1*(B+M)+X^4/4+X^2*|ell α| *(X+2)+1
  refine ⟨C,by dsimp [C];positivity,?_⟩
  have Hlog:=Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [HB,Hlog.eventually_ge_atTop (1+|ell α|+X^2)] with n Hn hL x hx
  let L:=Real.log (anchor α n)
  let La:=L+ell α
  let a:=x/L
  let y:=x*(1+ell α/L)
  let z:=x^2/(2*L)
  let d:=ell α/L*dterm α x
  have hLbig:1+|ell α|+X^2≤L:=hL
  have hLp:0<L:=by linarith [abs_nonneg (ell α),sq_nonneg X]
  have hLa:0<La:=by dsimp [La];linarith [neg_abs_le (ell α),sq_nonneg X]
  have he:|ell α|≤L:=by linarith [sq_nonneg X]
  have he2:|ell α/L|≤1:=by rw [abs_div,abs_of_pos hLp];exact (div_le_one hLp).mpr he
  have he3:=abs_le.mp he2
  have hy: y∈Icc 0 (2*X):=by
    refine ⟨mul_nonneg hx.1 (by linarith [he3.1]),?_⟩
    dsimp [y]
    calc
      _ ≤ x*2:=mul_le_mul_of_nonneg_left (by linarith [he3.2]) hx.1
      _ ≤ _:=by linarith [hx.2]
  have H0:=Hn y hy
  have Ea:y/La=a:=by
    dsimp [a,y,La]
    field_simp [hLp.ne',show L+ell α≠0 from hLa.ne']
  have Ez:a^2*L/2=z:=by dsimp [a,z];field_simp [hLp.ne']
  let R:=detHilbert n α (Real.cosh (Real.pi*a))/detHilbert n α 1
  change |Real.exp (-((y/La)^2*L/2))*(detHilbert n α (Real.cosh (Real.pi*(y/La)))/detHilbert n α 1)-f α y|≤B/L^2 at H0
  rw [Ea,Ez] at H0
  have Hs:=HM L hLp he x hx
  have HH:|Real.exp (-z)*R-f α x-d|≤(B+M)/L^2:=by
    rw [show Real.exp (-z)*R-f α x-d=(Real.exp (-z)*R-f α y)+(f α y-f α x-d) by ring]
    exact ((abs_add_le _ _).trans (add_le_add H0 Hs)).trans_eq (by ring)
  have Hx2:x^2≤X^2:=pow_le_pow_left₀ hx.1 hx.2 2
  have hz:0≤z:=by dsimp [z];positivity
  have hz1:z≤1:=by dsimp [z];apply (div_le_one (by positivity)).mpr;linarith [abs_nonneg (ell α)]
  have Hrest:=restore_exp_bound (f α x) d z R ((B+M)/L^2) hz hz1 (f_bound α x) (by positivity) HH
  change |R-f α x-(x^2*f α x/2+ell α*dterm α x)/L|≤C/L^2
  rw [show R-f α x-(x^2*f α x/2+ell α*dterm α x)/L=R-f α x-z*f α x-d by dsimp [z,d];ring]
  refine Hrest.trans ?_
  have Hd:|d|≤|ell α| *(X+2)/L:=by
    dsimp [d]
    rw [abs_mul,abs_div,abs_of_pos hLp]
    exact (mul_le_mul_of_nonneg_left (dterm_bound α x X hx.1 hx.2) (by positivity)).trans_eq (by ring)
  have Hz:z≤X^2/(2*L):=div_le_div_of_nonneg_right Hx2 (by positivity)
  have Hz2:z^2≤X^4/(4*L^2):=by
    have H:=pow_le_pow_left₀ hz Hz 2
    exact H.trans_eq (by ring)
  have Hcross:2*z*|d|≤X^2*|ell α| *(X+2)/L^2:=by
    exact (mul_le_mul (mul_le_mul_of_nonneg_left Hz (by norm_num:0≤(2:ℝ))) Hd (abs_nonneg _) (by positivity)).trans_eq (by ring)
  dsimp [C]
  calc
    _ ≤ Real.exp 1*((B+M)/L^2)+X^4/(4*L^2)+X^2*|ell α| *(X+2)/L^2:=by linarith
    _ ≤ _:=by
      rw [show Real.exp 1*((B+M)/L^2)+X^4/(4*L^2)+X^2*|ell α| *(X+2)/L^2=(Real.exp 1*(B+M)+X^4/4+X^2*|ell α| *(X+2))/L^2 by ring]
      exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg L)

#print axioms dterm_bound
#print axioms f_shift
#print axioms restore_exp_bound
#print axioms first_order
end Hilbert18TransitionFirstOrder
