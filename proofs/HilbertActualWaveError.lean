import HilbertWaveLocalSmooth
import HilbertCutErrorBound
import HilbertAmplitudeCommon
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertActualWaveError
open HilbertComplexError HilbertWaveLocalSmooth HilbertCutErrorBound HilbertAmplitudeCommon HilbertReflectedPole HilbertAmplitudeDerivatives HilbertPolyExpIntegrable HilbertFourierIBP
set_option maxHeartbeats 1000000

noncomputable def X (α : ℝ) (j : ℕ) := (j:ℝ)+α/2
noncomputable def E (α : ℝ) (j : ℕ) (rev : Bool) (x : ℝ) :=
    error (X α j) ((α-1)/2) (if rev then -x else x)

theorem local_bounds (α : ℝ) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ j≥n,∀ rev : Bool,
      ∀ x:ℝ, |x|≤2*(n:ℝ)^(1/8:ℝ) →
      ContDiffAt ℝ 5 (E α j rev) x ∧
      ∀ m≤5,‖iteratedDeriv m (E α j rev) x‖≤C*(1+|x|)^5/(n:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := growing_error_bound ((α-1)/2)
  have HX : Tendsto (X α) atTop atTop := by
    unfold X
    exact tendsto_atTop_add_const_right atTop (α/2) (tendsto_natCast_atTop_atTop (R:=ℝ))
  have HJ := HX.eventually H
  have HS := error_smooth_index α
  obtain ⟨J,HJ'⟩ := eventually_atTop.mp (HJ.and HS)
  refine ⟨1+C*12^5,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℕ)] with n hnJ hn j hj rev x hx
  have hX : (n:ℝ)≤X α j := by
    have h : (n:ℝ)≤j := by exact_mod_cast hj
    dsimp [X];linarith
  have hnR : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  have hXp : 0<X α j := hnR.trans_le hX
  have hp : (n:ℝ)^(1/8:ℝ)≤(X α j)^(1/8:ℝ) := Real.rpow_le_rpow hnR.le hX (by norm_num)
  have hx2 : |x|≤2*(X α j)^(1/8:ℝ) := hx.trans (by linarith)
  have hx3 : |x|<3*(X α j)^(1/8:ℝ) := by linarith [Real.rpow_pos_of_pos hXp (1/8:ℝ)]
  have Hxy := HJ' j (hnJ.trans hj)
  have HsPlus := Hxy.2 x hx3
  have HsMinus := Hxy.2 (-x) (by simpa using hx3)
  have Hbd (y : ℝ) (hy : |y|≤2*(X α j)^(1/8:ℝ)) (m : ℕ) (hm : m≤5) :
      ‖iteratedDeriv m (error (X α j) ((α-1)/2)) y‖≤(1+C*12^5)*(1+|y|)^5/(n:ℝ)^2 := by
    have A := Hxy.1 y hy m hm
    have P : (12+|y|)^5≤(12*(1+|y|))^5 :=
      pow_le_pow_left₀ (by positivity) (by linarith [abs_nonneg y]) 5
    calc
      _ ≤ C*(12+|y|)^5/(X α j)^2 := A
      _ ≤ C*(12*(1+|y|))^5/(n:ℝ)^2 := by
        exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left P hC) (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hnR.le hX _))
      _ ≤ _ := by rw [mul_pow];apply div_le_div_of_nonneg_right _ (by positivity);nlinarith [show 0≤(1+|y|)^5 by positivity]
  cases rev
  · exact ⟨HsPlus,fun m hm=>Hbd x hx2 m hm⟩
  · refine ⟨HsMinus.comp x (by fun_prop),?_⟩
    intro m hm
    change ‖iteratedDeriv m (fun y=>error (X α j) ((α-1)/2) (-y)) x‖≤_
    rw [iteratedDeriv_comp_neg, norm_smul]
    have HH := Hbd (-x) (by simpa using hx2) m hm
    norm_num at HH ⊢
    simpa using HH

theorem actual_errors (α a : ℝ) (hα : 1/2≤α) (ref : Bool) :
    ∃ K>0,∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,∀ r s : Bool,∀ T:ℝ,
      (1+|T|)^5*‖oscFT (cutError n (E α j r) (E α l s)
        (fun x:ℝ=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ))) T‖≤K/(n:ℝ)^2 := by
  obtain ⟨C,hC,H⟩ := local_bounds α hα
  obtain ⟨B,hB,HB⟩ := keepC_bound
  let A : ℝ→ℂ := fun x=>if ref then reflected a (α-1/2) (x:ℂ) else Wc a (x:ℂ)
  have hA : ContDiff ℝ 5 A := by
    cases ref
    · exact (Wc_smooth a).of_le (by simp)
    · exact (reflected_smooth a (α-1/2) (by linarith)).of_le (by simp)
  have HAA : ∃ D>0,∀ x:ℝ,∀ j≤5, ‖iteratedDeriv j A x‖≤D*Real.exp (-(Real.pi/2)*|x|) := by
    cases ref
    · exact Wc_common a
    · exact reflected_common a (α-1/2) (by linarith)
  obtain ⟨D,hD,HA⟩ := HAA
  let I := ∫ x:ℝ,major 15 (Real.pi/2) x
  have hI : 0≤I := integral_nonneg (fun x=>by unfold major;positivity)
  let K := 1+65536*(2*C+32*C^2)*B*D*I
  refine ⟨K,by dsimp [K];positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn j hj l hl r s T
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have J := cutError_fourier B hB HB n hn (n:ℝ) C D (Real.pi/2) hnR hC.le hD.le (by positivity)
    (E α j r) (E α l s) A hA
    (fun x hx=>(Hn j hj r x hx).1) (fun x hx=>(Hn l hl s x hx).1)
    (fun x hx=>(Hn j hj r x hx).2) (fun x hx=>(Hn l hl s x hx).2) HA T
  exact J.trans (div_le_div_of_nonneg_right (by dsimp [K,I];linarith) (by positivity))

#print axioms local_bounds
#print axioms actual_errors
end HilbertActualWaveError
