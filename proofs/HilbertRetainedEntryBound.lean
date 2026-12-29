import HilbertWaveTermComparison
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertRetainedEntryBound
open HilbertWaveTermComparison HilbertWaveEntryIntegral HilbertWaveEntryPointwise HilbertActualWaveError
  HilbertCutErrorBound HilbertLeadingCutoffError HilbertAmplitudeCommon HilbertAmplitudeDerivatives
  HilbertReflectedPole HilbertReflectedTailPhase HilbertFourierIBP HilbertReflectedFourier
set_option maxHeartbeats 1000000

theorem retained_bound (a α : ℝ) (ha : 0<a) (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,
      let T := Real.log (X α j)-Real.log (X α l)
      (1+|T|)^5*‖(∫ x in Ioi (0:ℝ),entryNorm a α n j l x)-
         oscFT (fun x:ℝ=>Wc a (x:ℂ)) T/(2*(Real.pi:ℂ))‖≤C/(n:ℝ)^2 := by
  obtain ⟨C0,hC0,H0⟩:=actual_errors α a hα false
  obtain ⟨C1,hC1,H1⟩:=actual_errors α a hα true
  obtain ⟨D0,hD0,J0⟩:=Wc_common a
  obtain ⟨D1,hD1,J1⟩:=reflected_common a (α-1/2) (by linarith)
  obtain ⟨F0,hF0,P0⟩:=omitted_fourier (fun x:ℝ=>Wc a (x:ℂ)) ((Wc_smooth a).of_le (by simp)) (Real.pi/2) D0 (by positivity) hD0.le J0 2
  obtain ⟨F1,hF1,P1⟩:=omitted_fourier (fun x:ℝ=>reflected a (α-1/2) (x:ℂ))
    ((reflected_smooth a (α-1/2) (by linarith)).of_le (by simp)) (Real.pi/2) D1 (by positivity) hD1.le J1 2
  obtain ⟨R,hR,HR⟩:=reflected_phase_fourier a (α-1/2) (by linarith)
  refine ⟨(C0+C1+F0+F1+R)/(2*Real.pi),by positivity,?_⟩
  filter_upwards [H0,H1,actual_term_integral α a hα false,actual_term_integral α a hα true,
    entry_integral a α ha hα,eventually_ge_atTop (1:ℕ)] with n H0n H1n M0 M1 HE hn j hj l hl
  dsimp only
  let L := Real.log (X α j)
  let M := Real.log (X α l)
  let T := L-M
  let S := L+M
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hXj : (n:ℝ)≤X α j := by
    have H : (n:ℝ)≤j := by exact_mod_cast hj
    unfold X;linarith
  have hXl : (n:ℝ)≤X α l := by
    have H : (n:ℝ)≤l := by exact_mod_cast hl
    unfold X;linarith
  have hL : 0≤L := Real.log_nonneg (hnR.trans hXj)
  have hM : 0≤M := Real.log_nonneg (hnR.trans hXl)
  have Hts : |T|≤|S| := by
    rw [abs_of_nonneg (show 0≤S by dsimp [S];linarith)]
    apply abs_le.mpr
    dsimp [T,S];constructor <;> linarith
  have Hpow : (1+|T|)^5≤(1+|S|)^5 := pow_le_pow_left₀ (by positivity) (by linarith) _
  let A0 : ℝ→ℂ := fun x=>Wc a (x:ℂ)
  let A1 : ℝ→ℂ := fun x=>reflected a (α-1/2) (x:ℂ)
  let E0 := oscFT (cutError n (E α j false) (E α l true) A0) T
  let E1 := oscFT (cutError n (E α j false) (E α l false) A1) S
  let O0 := oscFT (fun x=>omitC n x*A0 x) T
  let O1 := oscFT (fun x=>omitC n x*A1 x) S
  let W1 := oscFT A1 S
  have b0 : (1+|T|)^5*‖E0‖≤C0/(n:ℝ)^2 := H0n j hj l hl false true T
  have b1 : (1+|T|)^5*‖E1‖≤C1/(n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right Hpow (norm_nonneg E1)).trans (H1n j hj l hl false false S)
  have o0 : (1+|T|)^5*‖O0‖≤F0/(n:ℝ)^2 := P0 n hn T
  have o1 : (1+|T|)^5*‖O1‖≤F1/(n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_right Hpow (norm_nonneg O1)).trans (P1 n hn S)
  have r1 : (1+|T|)^5*‖W1‖≤R/(n:ℝ)^2 := by
    change (1+|T|)^5*‖∫ x:ℝ,osc S x*reflected a (α-1/2) (x:ℂ)‖≤_
    exact HR (n:ℝ) (X α j) (X α l) hnR hXj hXl
  have Hm0 : (∫ x:ℝ,directTerm a α n j l x)=oscFT A0 T+E0-O0 :=
    M0 j hj l hl false true T
  have Hm1 : (∫ x:ℝ,reflTerm a α n j l x)=W1+E1-O1 :=
    M1 j hj l hl false false S
  change (1+|T|)^5*‖(∫ x in Ioi (0:ℝ),entryNorm a α n j l x)-oscFT A0 T/(2*(Real.pi:ℂ))‖≤_
  rw [HE j hj l hl,Hm0,Hm1]
  have E : (oscFT A0 T+E0-O0+(W1+E1-O1))/(2*(Real.pi:ℂ))-oscFT A0 T/(2*(Real.pi:ℂ)) =
      (E0-O0+W1+E1-O1)/(2*(Real.pi:ℂ)) := by ring
  rw [E,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  norm_num only [norm_ofNat]
  have HB : ‖E0-O0+W1+E1-O1‖≤‖E0‖+‖O0‖+‖W1‖+‖E1‖+‖O1‖ :=
    (norm_sub_le _ _).trans (add_le_add_right ((norm_add_le _ _).trans (add_le_add_right
      ((norm_add_le _ _).trans (add_le_add_right (norm_sub_le _ _) _)) _)) _)
  calc
    _ ≤ (1+|T|)^5*((‖E0‖+‖O0‖+‖W1‖+‖E1‖+‖O1‖)/(2*Real.pi)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right HB (by positivity)) (by positivity)
    _ = ((1+|T|)^5*‖E0‖+(1+|T|)^5*‖O0‖+(1+|T|)^5*‖W1‖+(1+|T|)^5*‖E1‖+(1+|T|)^5*‖O1‖)/(2*Real.pi) := by ring
    _ ≤ _ := by
      apply (div_le_iff₀ (by positivity : 0<2*Real.pi)).2
      calc
        _ ≤ C0/(n:ℝ)^2+F0/(n:ℝ)^2+R/(n:ℝ)^2+C1/(n:ℝ)^2+F1/(n:ℝ)^2 := by linarith
        _ = _ := by field_simp [Real.pi_ne_zero];ring

#print axioms retained_bound
end HilbertRetainedEntryBound
