import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
open Filter Set Finset MeasureTheory
open scoped Topology
namespace HilbertLogRowSum
set_option maxHeartbeats 1000000

noncomputable def left (N : ℝ) (j : ℕ) := Real.log (N+j)
noncomputable def cell (N : ℝ) (j : ℕ) : Set ℝ := Ico (left N j) (left N (j+1))
noncomputable def len (N : ℝ) (j : ℕ) := left N (j+1)-left N j
noncomputable def term (N t : ℝ) (p j : ℕ) : ℝ :=
  (1/(N+j))*((1+|left N j-t|)^p)⁻¹

theorem left_mono (N : ℝ) (hN : 0<N) : StrictMono (left N) := by
  intro j k hj
  unfold left
  apply Real.log_lt_log (by positivity)
  exact add_lt_add_left (Nat.cast_lt.mpr hj) _

theorem len_bounds (N : ℝ) (hN : 1≤N) (j : ℕ) :
    1/(N+j)≤2*len N j ∧ len N j≤1 := by
  let X := N+(j:ℝ)
  have hX : 1≤X := by dsimp [X];linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hXp : 0<X := by linarith
  have E : len N j=Real.log ((X+1)/X) := by
    unfold len left
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 2
    push_cast
    dsimp [X];ring
  have H1 := Real.one_sub_inv_le_log_of_pos (show 0<(X+1)/X by positivity)
  have H2 := Real.log_le_sub_one_of_pos (show 0<(X+1)/X by positivity)
  have H3 : 1-X/(X+1)=1/(X+1) := by field_simp;ring
  have H4 : (X+1)/X-1=1/X := by field_simp;ring
  rw [inv_div,H3] at H1
  rw [H4] at H2
  rw [E]
  change 1/X≤2*Real.log ((X+1)/X) ∧ Real.log ((X+1)/X)≤1
  constructor
  · have H : 1/X≤2*(1/(X+1)) := by
      rw [mul_one_div]
      apply (div_le_div_iff₀ hXp (by positivity : 0<X+1)).2
      linarith
    linarith
  · exact H2.trans ((div_le_one hXp).2 hX)

theorem cells_disjoint (N : ℝ) (hN : 0<N) {i j : ℕ} (h : i≠j) :
    Disjoint (cell N i) (cell N j) := by
  rcases lt_or_gt_of_ne h with h'|h'
  · apply Set.disjoint_left.mpr
    intro t ht hu
    exact not_lt_of_ge ((left_mono N hN).monotone (show i+1 ≤ j by omega)) (lt_of_le_of_lt hu.1 ht.2)
  · apply Disjoint.symm
    apply Set.disjoint_left.mpr
    intro t ht hu
    exact not_lt_of_ge ((left_mono N hN).monotone (show j+1 ≤ i by omega)) (lt_of_le_of_lt hu.1 ht.2)

noncomputable def rat (t z : ℝ) : ℝ := (1+(z-t)^2)⁻¹

theorem rat_integrable (t : ℝ) : Integrable (rat t) := by
  unfold rat
  exact integrable_inv_one_add_sq.comp_sub_right t

theorem rat_integral (t : ℝ) : (∫ z:ℝ,rat t z)=Real.pi := by
  unfold rat
  simpa [sub_eq_add_neg] using (integral_add_right_eq_self (fun z:ℝ=>(1+z^2)⁻¹) (-t)).trans integral_univ_inv_one_add_sq

theorem cell_bound (N : ℝ) (hN : 1≤N) (t : ℝ) (p j : ℕ) (hp : 2≤p) :
    term N t p j≤10*(∫ z in cell N j,rat t z) := by
  let d := |left N j-t|
  have hd : 0≤d := abs_nonneg _
  have hl := len_bounds N hN j
  have hN0 : 0<N := by linarith
  have Hlen : volume.real (cell N j)=len N j := by
    unfold cell len
    exact Real.volume_real_Ico_of_le ((left_mono N hN0) (Nat.lt_succ_self j)).le
  have Hpoint (z : ℝ) (hz : z∈cell N j) : ((1+d)^p)⁻¹≤5*rat t z := by
    have Hz : |z-left N j|≤1 := by
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
      have H := hz.2
      unfold len at hl
      linarith
    have Hdist : |z-t|≤1+d := by
      calc
        _ = |(z-left N j)+(left N j-t)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
        _ ≤ _ := by dsimp [d];linarith
    have Hsq := pow_le_pow_left₀ (abs_nonneg (z-t)) Hdist 2
    rw [sq_abs] at Hsq
    have Hp := pow_le_pow_right₀ (show 1≤1+d by linarith) hp
    have Hmain : 1+(z-t)^2≤5*(1+d)^p := by
      nlinarith [show 1≤(1+d)^2 by nlinarith]
    unfold rat
    rw [← one_div,← div_eq_mul_inv]
    exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by linarith)
  have Hint : IntegrableOn (rat t) (cell N j) := (rat_integrable t).integrableOn
  have hc : IntegrableOn (fun _ : ℝ=>((1+d)^p)⁻¹) (cell N j) := by
    apply integrableOn_const
    · unfold cell
      rw [Real.volume_Ico]
      exact ENNReal.ofReal_ne_top
    · simp
  have HI := integral_mono_ae hc (Hint.const_mul 5) (ae_restrict_of_forall_mem measurableSet_Ico Hpoint)
  rw [setIntegral_const,integral_const_mul,Hlen,smul_eq_mul] at HI
  unfold term
  exact (mul_le_mul_of_nonneg_right hl.1 (by positivity)).trans (by linarith)

theorem row_sum (N : ℝ) (hN : 1≤N) (t : ℝ) (p : ℕ) (hp : 2≤p) :
    Summable (term N t p) ∧ ∑' j : ℕ,term N t p j≤10*Real.pi := by
  have hN0 : 0<N := by linarith
  have Hf : ∀ j, 0≤term N t p j := by intro j;unfold term;positivity
  have H (s : Finset ℕ) : ∑ j∈s,term N t p j≤10*Real.pi := by
    calc
      _ ≤ ∑ j∈s,10*(∫ z in cell N j,rat t z) := sum_le_sum (fun j _=>cell_bound N hN t p j hp)
      _ = 10*(∫ z in ⋃ j∈s,cell N j,rat t z) := by
        rw [← mul_sum,integral_biUnion_finset s (s:=cell N) (fun _ _=>measurableSet_Ico)
          (fun i _ j _ hij=>cells_disjoint N hN0 hij) (fun _ _=>(rat_integrable t).integrableOn)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [← rat_integral t]
        exact setIntegral_le_integral (rat_integrable t) (ae_of_all _ (fun x=>by unfold rat;positivity))
  have Hs := summable_of_sum_range_le Hf (c:=10*Real.pi) (fun n=>H (range n))
  exact ⟨Hs,Hs.tsum_le_of_sum_le H⟩

#print axioms len_bounds
#print axioms cell_bound
#print axioms row_sum
end HilbertLogRowSum
