import HilbertMatrixJet
import HilbertLogTailSum
import HilbertJetLimitError

open Filter Set Finset
open scoped Topology Matrix.Norms.Operator
namespace HilbertTransferSummability
open HilbertTransferMatrix HilbertTransferDefectBound HilbertMatrixJet HilbertMixedResidual HilbertJetNorm HilbertLogTailSum HilbertAnalytic
set_option maxHeartbeats 1000000

noncomputable def K (σ : ℝ) := 1/4+σ^2+1/3+2^(9/2:ℝ)

theorem D_jet_bound :
    ∃ C : ℝ, 0≤C ∧ ∀ b σ X a : ℝ, 0<b → b≤X → 2≤X → |σ|≤X/2 →
      |a*Real.log (1+1/X)|≤1 →
      jet5 (fun z => D b z σ X) a≤
        C*K σ*(11+|a|)^4*(1+Real.log (X/b))^12/X^3 := by
  obtain ⟨C,hC,H⟩ := transferEntry_bound_raw
  refine ⟨768*C,by positivity,?_⟩
  intro b σ X a hb hbX hX hσ ha
  let L := Real.log (X/b)
  have hL : 0≤L := Real.log_nonneg ((le_div_iff₀ hb).2 (by simpa using hbX))
  have hK : 0≤K σ := by unfold K; positivity
  have hM : 0≤M b a X := by unfold M; positivity
  have hXp : 0<X := by linarith
  let B := C*K σ*M b a X*(1+L)^6/X^3
  have hB : 0≤B := by dsimp [B]; positivity
  have Hentry (m : ℕ) (hm : m≤5) (i j : Fin 2) :
    |iteratedDeriv m (fun z => D b z σ X) a i j|≤B := by
    rw [← iterated_entry _ _ _ (D_smooth b σ X a hXp ha m) i j]
    fin_cases i <;> fin_cases j
    · exact H b σ X a hb hbX hX hσ ha false 0 m hm
    · exact H b σ X a hb hbX hX hσ ha true 0 m hm
    · exact H b σ X a hb hbX hX hσ ha false 1 m hm
    · exact H b σ X a hb hbX hX hσ ha true 1 m hm
  have Hjet := jet5_bound (fun z => D b z σ X) a (2*B) (by positivity)
    (fun m hm => mat_norm_le _ B hB (Hentry m hm))
  have HL : (2+L)^6≤64*(1+L)^6 := by
    calc
      _ ≤ (2*(1+L))^6 := pow_le_pow_left₀ (by positivity) (by linarith) 6
      _ = _ := by ring
  calc
    _ ≤ 6*(2*B) := Hjet
    _ = 12*C*K σ*(11+|a|)^4*(2+L)^6*(1+L)^6/X^3 := by
      dsimp [B,M,L] at *
      rw [abs_of_nonneg hL]
      ring
    _ ≤ 12*C*K σ*(11+|a|)^4*(64*(1+L)^6)*(1+L)^6/X^3 := by gcongr
    _ = _ := by dsimp [L]; ring

noncomputable def majorant (C b σ A : ℝ) (k : ℕ) :=
  C*K σ*(11+A)^4*(1+Real.log ((b+k)/b))^12/(b+k)^3

theorem majorant_sum (C b σ A : ℝ) (hC : 0≤C) (hb : 2≤b) (hA : 0≤A) :
    (∀ k,0≤majorant C b σ A k) ∧ Summable (majorant C b σ A) ∧
    ∑' k,majorant C b σ A k≤(2*(12:ℝ)^12)*C*K σ*(11+A)^4/b^2 := by
  have hb0 : 0<b := by linarith
  have HK : 0≤K σ := by unfold K; positivity
  have H := log_tail_sum b (by linarith) 12 (by norm_num)
  have E : majorant C b σ A=(fun k : ℕ => (C*K σ*(11+A)^4)*((1+Real.log ((b+k)/b))^12/(b+k)^3)) := by
    funext k
    unfold majorant
    ring
  refine ⟨fun k => ?_,?_,?_⟩
  · unfold majorant; positivity
  · rw [E]; exact H.1.mul_left _
  · rw [E,tsum_mul_left]
    calc
      _ ≤ (C*K σ*(11+A)^4)*(2*(12:ℝ)^12/b^2) := by
        gcongr
        exact_mod_cast H.2
      _ = _ := by ring

theorem D_tail_majorized :
    ∃ C : ℝ, 0≤C ∧ ∀ b σ A : ℝ, 2≤b → |σ|≤b/2 → 0<A → A≤b →
      ∀ (k : ℕ) (a : ℝ), |a|<A →
      ContDiffAt ℝ 5 (fun z => D b z σ (b+k)) a ∧
      jet5 (fun z => D b z σ (b+k)) a≤majorant C b σ A k := by
  obtain ⟨C,hC,H⟩ := D_jet_bound
  refine ⟨C,hC,?_⟩
  intro b σ A hb hσ hA hAb k a ha
  let X := b+(k:ℝ)
  have hx : 2≤X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hbX : b≤X := by dsimp [X]; linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hσX : |σ|≤X/2 := by linarith
  have hstep := log_step_bounds X (by linarith)
  have hlog : 0≤Real.log (1+1/X) := Real.log_nonneg (le_add_of_nonneg_right (by positivity : 0≤1/X))
  have hA' : |a*Real.log (1+1/X)|≤1 := by
    rw [abs_mul,abs_of_nonneg hlog]
    calc
      _ ≤ A*(1/X) := mul_le_mul ha.le hstep.2 hlog (by linarith)
      _ ≤ X*(1/X) := mul_le_mul_of_nonneg_right (hAb.trans hbX) (by positivity)
      _ = 1 := by field_simp
  refine ⟨D_smooth b σ X a (by linarith) hA' 5,?_⟩
  apply (H b σ X a (by linarith) hbX hx hσX hA').trans
  unfold majorant
  change C*K σ*(11+|a|)^4*(1+Real.log (X/b))^12/X^3≤C*K σ*(11+A)^4*(1+Real.log (X/b))^12/X^3
  have hK : 0≤K σ := by unfold K; positivity
  gcongr

#print axioms D_jet_bound
#print axioms majorant_sum
#print axioms D_tail_majorized
end HilbertTransferSummability
