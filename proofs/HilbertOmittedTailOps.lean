import HilbertOmittedUnclipped
import HilbertRetainedTailOps
open Filter Set
open scoped Topology ENNReal
namespace HilbertOmittedTailOps
open HilbertOmittedUnclipped HilbertTailCompression HilbertWOmittedScale HilbertWOmittedBound
  HilbertRetainedTailOps HilbertRetainedTail HilbertTailSchurEstimate HilbertActualWaveError HilbertSchurTest GreenSmoothFunctional
set_option maxHeartbeats 1000000

theorem full_tail_weight (α b : ℝ) (n i : ℕ) (hb : 0<b) (hbn : b≤X α n) :
    fullWeight α (Real.log b) (n+i)=weight (X α n) b i := by
  have E : CenteredGreenTail.X α (n+i)=X α n+(i:ℝ) := by
    change X α (n+i)=_
    exact X_add α n i
  have H : b≤X α n+(i:ℝ) := hbn.trans (le_add_of_nonneg_right (Nat.cast_nonneg i))
  unfold fullWeight weight
  rw [E,max_eq_right (sub_nonneg.mpr (Real.log_le_log hb H))]
  ring

theorem n_inv_cubic (α : ℝ) (hα : 1/2≤α) (n : ℕ) (hn : 1≤n) :
    ((n:ℝ)⁻¹)^3≤(1+α/2)*omega (X α n) 0/(n:ℝ)^2 := by
  have hnr : (1:ℝ)≤n := by exact_mod_cast hn
  have hx : 0<X α n := by linarith [X_ge α hα n hn]
  have H : X α n≤(1+α/2)*(n:ℝ) := by
    unfold X
    nlinarith [mul_nonneg (show 0≤α/2 by linarith) (sub_nonneg.mpr hnr)]
  unfold omega
  push_cast
  simp only [add_zero]
  rw [show ((n:ℝ)⁻¹)^3=1/(n:ℝ)^3 by rw [inv_pow,one_div]]
  apply (le_div_iff₀ (by positivity : 0<(n:ℝ)^2)).2
  have E : 1/(n:ℝ)^3*(n:ℝ)^2=1/(n:ℝ) := by field_simp
  rw [E,mul_one_div]
  apply (div_le_div_iff₀ (by positivity) hx).2
  simpa using H

theorem omega_le_sw (N : ℝ) (hN : 1≤N) :
    omega N 0≤sw N 0 := by
  have hN0 : 0<N := by linarith
  have H : omega N 0≤1 := by unfold omega;push_cast;simp;exact (inv_le_one₀ hN0).2 hN
  have HS := sw_sq N hN0 0
  have Hs0 := (sw_pos N hN0 0).le
  nlinarith

theorem omitted_tail_ops (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤C/(n:ℝ)^2 ∧ ‖B‖≤C/(n:ℝ)^2 ∧
      |A (lp.single 2 0 1) 0|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=smoothOp α hα (Uomit a (ρ n)) (lp.single 2 (n+j) 1) (n+i)) ∧
      (∀ i j,B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)*A (lp.single 2 j 1) i) := by
  obtain ⟨K,hK,H⟩:=omitted_unclipped α a hα ha 3
  let C := K*(1+α/2)
  have hC : 0<C := by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn b hb hbN
  let A0 := smoothOp α hα (Uomit a (ρ n))
  obtain ⟨B0,hA0,hB0,HB0⟩:=Hn (Real.log b)
  let A := tail n A0
  let B := tail n B0
  have hA : ‖A‖≤K*((n:ℝ)⁻¹)^3 := (tail_norm n A0).trans hA0
  have hB : ‖B‖≤K*((n:ℝ)⁻¹)^3 := (tail_norm n B0).trans hB0
  have HA (i j : ℕ) : A (lp.single 2 j 1) i=A0 (lp.single 2 (n+j) 1) (n+i) := tail_entry n A0 i j
  have HB (i j : ℕ) : B (lp.single 2 j 1) i=(weight (X α n) b i/weight (X α n) b j)*A (lp.single 2 j 1) i := by
    unfold B
    rw [tail_entry,HB0,full_tail_weight α b n i hb hbN,full_tail_weight α b n j hb hbN,HA]
  have Hc : K*((n:ℝ)⁻¹)^3≤C*omega (X α n) 0/(n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (n_inv_cubic α hα n hn) hK.le).trans_eq (by dsimp [C];ring)
  have hN : 1≤X α n := X_ge α hα n hn
  have Hom : omega (X α n) 0≤1 := by unfold omega;push_cast;simp;exact (inv_le_one₀ (by linarith : 0<X α n)).2 hN
  have Hnorm : C*omega (X α n) 0/(n:ℝ)^2≤C/(n:ℝ)^2 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa using mul_le_mul_of_nonneg_left Hom hC.le
  have hsingle : ‖lp.single (E:=fun _ : ℕ=>ℝ) 2 0 (1:ℝ)‖=1 := by simp
  have Hdiag : |A (lp.single 2 0 1) 0|≤‖A‖ := by
    have H1 := lp.norm_apply_le_norm (by norm_num : (2:ℝ≥0∞)≠0) (A (lp.single 2 0 1)) 0
    rw [Real.norm_eq_abs] at H1
    exact H1.trans ((ContinuousLinearMap.le_opNorm A _).trans_eq (by rw [hsingle,mul_one]))
  have Hcol : ‖B (lp.single 2 0 1)‖≤‖B‖ := (ContinuousLinearMap.le_opNorm B _).trans_eq (by rw [hsingle,mul_one])
  refine ⟨A,B,hA.trans (Hc.trans Hnorm),hB.trans (Hc.trans Hnorm),Hdiag.trans (hA.trans Hc),?_,HA,HB⟩
  exact Hcol.trans (hB.trans (Hc.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (omega_le_sw _ hN) hC.le) (by positivity))))

#print axioms omitted_tail_ops
end HilbertOmittedTailOps
