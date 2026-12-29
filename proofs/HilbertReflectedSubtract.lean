import HilbertReflectedPole
open Filter Set Complex
open scoped Topology
namespace HilbertReflectedSubtract
open HilbertReflectedPole
set_option maxHeartbeats 1000000

noncomputable def subtracted (a b : ℝ) (z : ℂ) : ℂ :=
  regularPart a b z+residue a b/(z+I)

theorem subtracted_analytic (a b : ℝ) (z : ℂ) (hb : 0≤b)
    (hz0 : -1/2<z.im) (hz1 : z.im<3/2) (hbz : b=0 ∨ 0<b+z.im) :
    AnalyticAt ℂ (subtracted a b) z := by
  have H : z+I ≠ 0 := by
    intro E
    have EE := congrArg Complex.im E
    simp at EE
    linarith
  unfold subtracted
  exact (regularPart_analytic a b z hb hz0 hz1 hbz).add
    (analyticAt_const.div (analyticAt_id.add analyticAt_const) H)

theorem subtracted_eq (a b : ℝ) (z : ℂ) (hz : z≠I) (hz' : z≠-I) :
    subtracted a b z=reflected a b z-residue a b*(2*I)/(z^2+1) := by
  rw [pole_split a b z hz]
  unfold subtracted
  have H1 : z-I≠0 := sub_ne_zero.mpr hz
  have H2 : z+I≠0 := by rwa [ne_eq,← eq_neg_iff_add_eq_zero]
  have H3 : z^2+1=(z-I)*(z+I) := by ring_nf;rw [I_sq];ring
  rw [H3]
  generalize h : z-I=u at H1 ⊢
  generalize h' : z+I=v at H2 ⊢
  have E : v-u=2*I := by rw [← h,← h'];ring
  rw [← E]
  field_simp [H1,H2]
  ring

#print axioms subtracted_analytic
#print axioms subtracted_eq
end HilbertReflectedSubtract
