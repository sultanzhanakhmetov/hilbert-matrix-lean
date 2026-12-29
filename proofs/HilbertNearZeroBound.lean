import HilbertNearZeroGeometry
import HilbertTheorem11
open Filter Set
open scoped Topology
namespace HilbertNearZeroBound
open HilbertStatement HilbertNearZeroGeometry
set_option maxHeartbeats 1200000

theorem small_cos (α β B:ℝ) (hα:1/2≤α) (hβ:1<β) (hB:0≤B):
  ∃ K≥0,∃ n0:ℕ,∀ n≥n0,
    let N:=(n:ℝ)+(α-1)/2
    let a:=frequency β
    let κ:=exponent a
    1≤N ∧ (|detHilbert n α β|≤B*N^(κ-1) →
      |Real.cos (a*Real.log N+theta α a β)|≤K/N):=by
  let a:=frequency β
  let κ:=exponent a
  let A0:=A α a β
  obtain ⟨hA,C,hC,m,H⟩:=HilbertTheorem11.theorem11 α β hα hβ
  refine ⟨(B+C)/A0,by positivity, max m 2,?_⟩
  intro n hn
  let N:=(n:ℝ)+(α-1)/2
  have hn2:2≤(n:ℝ):=by exact_mod_cast (show 2≤n by omega)
  have hN:1≤N:=by dsimp [N];linarith
  have hNp:0<N:=by linarith
  refine ⟨hN,?_⟩
  intro h
  have H0:|N^(-κ)*detHilbert n α β -
    A0*Real.cos (a*Real.log N+theta α a β)|≤C/N^2:=(H n (by omega)).2
  have H1:|N^(-κ)*detHilbert n α β|≤B/N:=by
    rw [abs_mul,abs_of_pos (Real.rpow_pos_of_pos hNp _)]
    refine (mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hNp.le _)).trans_eq ?_
    rw [show N^(-κ)*(B*N^(κ-1))=B*(N^(-κ)*N^(κ-1)) by ring,
      ← Real.rpow_add hNp,show -κ+(κ-1)=-(1:ℝ) by ring,Real.rpow_neg_one,div_eq_mul_inv]
  have H2:C/N^2≤C/N:=by
    apply div_le_div_of_nonneg_left hC hNp
    nlinarith
  have H3:A0*|Real.cos (a*Real.log N+theta α a β)|≤(B+C)/N:=by
    rw [← abs_of_pos (show 0<A0 from hA),← abs_mul]
    calc
      _ = |A0*Real.cos (a*Real.log N+theta α a β)-0|:=by rw [sub_zero]
      _ ≤ |A0*Real.cos (a*Real.log N+theta α a β)-(N^(-κ)*detHilbert n α β)|+
        |N^(-κ)*detHilbert n α β-0|:=abs_sub_le _ _ _
      _ ≤ C/N+B/N:=by rw [abs_sub_comm (A0*Real.cos _) _,sub_zero];exact add_le_add (H0.trans H2) H1
      _ = _:=by ring
  change |Real.cos (a*Real.log N+theta α a β)|≤(B+C)/A0/N
  apply (le_div_iff₀ hNp).mpr
  apply (le_div_iff₀ hA).mpr
  have HH: (A0*|Real.cos (a*Real.log N+theta α a β)|)*N≤B+C:=(le_div_iff₀ hNp).mp H3
  nlinarith only [HH]

theorem global_cell_diameter (a θ K x y:ℝ) (ha:0<a) (hx:0<x) (hxy:x≤y) (hK:0≤K)
    (Hx:|Real.cos (a*Real.log x+θ)|≤K/x)
    (Hy:|Real.cos (a*Real.log y+θ)|≤K/y)
    (hc:cell (a*Real.log x+θ)=cell (a*Real.log y+θ)):
    y-x≤Real.exp (Real.pi/a)*Real.pi*K/a:=by
  have hy:0<y:=hx.trans_le hxy
  have H1:=cell_bounds (a*Real.log x+θ)
  have H2:=cell_bounds (a*Real.log y+θ)
  rw [← hc] at H2
  have hgap:Real.log y-Real.log x≤Real.pi/a:=by
    apply (le_div_iff₀ ha).mpr
    nlinarith only [H1.1,H2.2]
  have hratio:y≤x*Real.exp (Real.pi/a):=by
    have E:Real.log (y/x)≤Real.pi/a:=by rw [Real.log_div hy.ne' hx.ne'];exact hgap
    have E':y/x≤Real.exp (Real.pi/a):=by
      rw [← Real.exp_log (div_pos hy hx)]
      exact Real.exp_le_exp.mpr E
    linarith only [(div_le_iff₀ hx).mp E']
  have H3:|a*Real.log x+θ-center (cell (a*Real.log x+θ))|≤Real.pi/2*(K/x):=
    (cosine_distance _).trans (mul_le_mul_of_nonneg_left Hx (by positivity))
  have H4:|a*Real.log y+θ-center (cell (a*Real.log x+θ))|≤Real.pi/2*(K/x):=by
    rw [hc]
    exact (cosine_distance _).trans (mul_le_mul_of_nonneg_left (Hy.trans (div_le_div_of_nonneg_left hK hx hxy)) (by positivity))
  have H5:a*(Real.log y-Real.log x)≤Real.pi*K/x:=by
    obtain ⟨h1,h2⟩:=abs_le.mp H3
    obtain ⟨h3,h4⟩:=abs_le.mp H4
    nlinarith only [h4,h1,show Real.pi/2*(K/x)+Real.pi/2*(K/x)=Real.pi*K/x by ring]
  have H6:Real.log y-Real.log x≤Real.pi*K/x/a:=(le_div_iff₀ ha).mpr (by linarith only [H5])
  calc
    y-x≤y*(Real.log y-Real.log x):=log_separation x y hx hxy
    _ ≤ y*(Real.pi*K/x/a):=mul_le_mul_of_nonneg_left H6 hy.le
    _ ≤ (x*Real.exp (Real.pi/a))*(Real.pi*K/x/a):=mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _:=by field_simp [hx.ne',ha.ne']

#print axioms small_cos
#print axioms global_cell_diameter
end HilbertNearZeroBound
