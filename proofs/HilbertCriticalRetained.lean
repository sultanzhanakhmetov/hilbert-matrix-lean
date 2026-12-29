import HilbertCriticalEntryIntegral
import HilbertCriticalOmitted
import HilbertRetainedTailOps
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalRetained
open HilbertWaveTermComparison HilbertWaveEntryIntegral HilbertWaveEntryPointwise HilbertActualWaveError HilbertCutErrorBound HilbertLeadingCutoffError HilbertAmplitudeCommon HilbertAmplitudeDerivatives HilbertReflectedPole HilbertReflectedTailPhase HilbertFourierIBP HilbertReflectedFourier HilbertRetainedEntryBound HilbertSmoothEntry HilbertWFlat HilbertWOmittedBound HilbertWOmittedScale HilbertScaledCutoff HilbertFrequencyCutoff HilbertWReal GreenSmoothFunctional GreenSmoothSymbol HilbertRetainedOperatorEntry HilbertRetainedTail HilbertTailSchurEstimate HilbertTailColumns HilbertSchurTest HilbertCriticalEntryIntegral HilbertCriticalOmitted HilbertCriticalWReal HilbertCriticalWFlat
set_option maxHeartbeats 1500000
theorem retained_bound_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n : ℕ in atTop,∀ j≥n,∀ l≥n,
      let T := Real.log (X α j)-Real.log (X α l)
      (1+|T|)^5*‖(∫ x in Ioi (0:ℝ),entryNorm 0 α n j l x)-
         oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) T/(2*(Real.pi:ℂ))‖≤C/(n:ℝ)^2 := by
  obtain ⟨C0,hC0,H0⟩:=actual_errors α 0 hα false
  obtain ⟨C1,hC1,H1⟩:=actual_errors α 0 hα true
  obtain ⟨D0,hD0,J0⟩:=Wc_common 0
  obtain ⟨D1,hD1,J1⟩:=reflected_common 0 (α-1/2) (by linarith)
  obtain ⟨F0,hF0,P0⟩:=omitted_fourier (fun x:ℝ=>Wc 0 (x:ℂ)) ((Wc_smooth 0).of_le (by simp)) (Real.pi/2) D0 (by positivity) hD0.le J0 2
  obtain ⟨F1,hF1,P1⟩:=omitted_fourier (fun x:ℝ=>reflected 0 (α-1/2) (x:ℂ))
    ((reflected_smooth 0 (α-1/2) (by linarith)).of_le (by simp)) (Real.pi/2) D1 (by positivity) hD1.le J1 2
  obtain ⟨R,hR,HR⟩:=reflected_phase_fourier 0 (α-1/2) (by linarith)
  refine ⟨(C0+C1+F0+F1+R)/(2*Real.pi),by positivity,?_⟩
  filter_upwards [H0,H1,actual_term_integral α 0 hα false,actual_term_integral α 0 hα true,
    entry_integral_crit α hα,eventually_ge_atTop (1:ℕ)] with n H0n H1n M0 M1 HE hn j hj l hl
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
  let A0 : ℝ→ℂ := fun x=>Wc 0 (x:ℂ)
  let A1 : ℝ→ℂ := fun x=>reflected 0 (α-1/2) (x:ℂ)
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
    change (1+|T|)^5*‖∫ x:ℝ,osc S x*reflected 0 (α-1/2) (x:ℂ)‖≤_
    exact HR (n:ℝ) (X α j) (X α l) hnR hXj hXl
  have Hm0 : (∫ x:ℝ,directTerm 0 α n j l x)=oscFT A0 T+E0-O0 :=
    M0 j hj l hl false true T
  have Hm1 : (∫ x:ℝ,reflTerm 0 α n j l x)=W1+E1-O1 :=
    M1 j hj l hl false false S
  change (1+|T|)^5*‖(∫ x in Ioi (0:ℝ),entryNorm 0 α n j l x)-oscFT A0 T/(2*(Real.pi:ℂ))‖≤_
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


theorem Ukeep_smooth_crit (n : ℕ)  :
    ContDiffOn ℝ 3 (Ukeep 0 n) (Icc 0 4) :=
  (Wspec_C3_crit).sub (fun u hu=>(Uomit_smoothAt_crit (ρ n) u hu).contDiffWithinAt)


theorem Ukeep_entry_crit (α : ℝ)  (hα : 1/2≤α) (n j l : ℕ) :
    (∫ x in Ioi (0:ℝ),entryNorm 0 α n j l x)=
      ((Real.sqrt (X α j)*Real.sqrt (X α l)*smoothOp α hα (Ukeep 0 n) (lp.single 2 l 1) j:ℝ):ℂ) := by
  rw [smooth_entry α hα _ (Ukeep_smooth_crit n)]
  push_cast
  rw [← integral_complex_ofReal,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  unfold entryNorm keepC
  rw [Wc_real_crit x]
  dsimp only
  rw [Ukeep_res 0 n x]
  push_cast
  ring


theorem Ukeep_split_entry_crit (α : ℝ)  (hα : 1/2≤α) (n j l : ℕ) :
    smoothOp α hα (Wspec 0) (lp.single 2 l 1) j =
    smoothOp α hα (Ukeep 0 n) (lp.single 2 l 1) j + smoothOp α hα (Uomit 0 (ρ n)) (lp.single 2 l 1) j := by
  rw [smooth_entry α hα _ (Wspec_C3_crit),smooth_entry α hα _ (Ukeep_smooth_crit n),
    smooth_entry α hα _ (fun u hu=>(Uomit_smoothAt_crit (ρ n) u hu).contDiffWithinAt)]
  have H : (fun x:ℝ=>Wspec 0 (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x)=
    (fun x:ℝ=>Ukeep 0 n (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x+
      Uomit 0 (ρ n) (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x) := by
    funext x
    unfold Ukeep
    ring
  -- integrability of smooth spectral products via bounded symbol and spectral q-product
  have I (U : ℝ→ℝ) (hU : ContinuousOn U (Icc 0 4)) :
    IntegrableOn (fun x:ℝ=>U (res x)*DualHahnCore.q α (x^2) j*DualHahnCore.q α (x^2) l*DualHahnGamma.density α x) (Ioi 0) := by
    have J : Continuous (fun y=>U (InfiniteGreenSpectral.R y)) := hU.comp_continuous InfiniteGreenSpectral.R_continuous (fun y=>InfiniteGreenSpectral.R_bounds y)
    obtain ⟨B,HB⟩:=isCompact_Icc.exists_bound_of_continuousOn hU
    have JI : Integrable (fun y=>U (InfiniteGreenSpectral.R y)*DualHahnCore.q α y j*DualHahnCore.q α y l) (DualHahnOrthogonality.spectralY α) := by
      apply Integrable.mono' ((DualHahnOrthogonality.spectral_q_product_integrable α hα j l).norm.const_mul B)
        ((J.mul (DualHahnOrthogonality.q_continuous α j)).mul (DualHahnOrthogonality.q_continuous α l)).aestronglyMeasurable
      filter_upwards with y
      rw [Real.norm_eq_abs,abs_mul,abs_mul]
      have HB' := HB _ (InfiniteGreenSpectral.R_bounds y)
      rw [Real.norm_eq_abs] at HB'
      calc
        _ ≤ B*|DualHahnCore.q α y j| *|DualHahnCore.q α y l| :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HB' (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs];ring
    have Q := (DualHahnOrthogonality.spectral_integrable_iff α hα _ ((J.mul (DualHahnOrthogonality.q_continuous α j)).mul
        (DualHahnOrthogonality.q_continuous α l))).mp JI
    simpa [MassEvaluation.mu,InfiniteGreenSpectral.R,res,max_eq_left (sq_nonneg _),one_div] using Q
  rw [H,integral_add (I _ (Ukeep_smooth_crit n).continuousOn) (I _ (fun u hu=>(Uomit_smoothAt_crit (ρ n) u hu).continuousAt.continuousWithinAt))]


theorem retained_residual_bound_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ i j : ℕ,
      |residual 0 α hα n i j|≤(C/(n:ℝ)^2)*sw (X α n) i*sw (X α n) j/
        (1+|HilbertLogRowSum.left (X α n) i-HilbertLogRowSum.left (X α n) j|)^5 := by
  obtain ⟨C,hC,H⟩:=retained_bound_crit α hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn i j
  let N := X α n
  have hN : 0<N := by have H0 := X_ge α hα n hn;dsimp [N] at *;linarith
  let t := HilbertLogRowSum.left N i-HilbertLogRowSum.left N j
  have HT : Real.log (X α (n+i))-Real.log (X α (n+j))=t := by unfold t HilbertLogRowSum.left N;rw [X_add,X_add]
  have HH := Hn (n+i) (Nat.le_add_right _ _) (n+j) (Nat.le_add_right _ _)
  dsimp only at HH
  rw [Ukeep_entry_crit α hα n (n+i) (n+j),HT,X_add,X_add] at HH
  have HP : |(Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep 0 n) (lp.single 2 (n+j) 1) (n+i))-
      kW 0 t|≤‖((Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep 0 n) (lp.single 2 (n+j) 1) (n+i):ℝ):ℂ)-
        oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t/(2*(Real.pi:ℂ))‖ := by
    convert Complex.abs_re_le_norm (((Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep 0 n) (lp.single 2 (n+j) 1) (n+i):ℝ):ℂ)-
        oscFT (fun x:ℝ=>Wc 0 (x:ℂ)) t/(2*(Real.pi:ℂ))) using 1
    try simp [kW]
  have HHH : (1+|t|)^5*|Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep 0 n) (lp.single 2 (n+j) 1) (n+i)-kW 0 t|≤C/(n:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left HP (by positivity)).trans HH
  have hsi : 0<Real.sqrt (N+i) := Real.sqrt_pos.mpr (by positivity)
  have hsj : 0<Real.sqrt (N+j) := Real.sqrt_pos.mpr (by positivity)
  have ER : residual 0 α hα n i j =
      sw N i*sw N j*(Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep 0 n) (lp.single 2 (n+j) 1) (n+i)-kW 0 t) := by
    unfold HilbertRetainedTail.residual t
    change _ = _
    rw [sqrt_inv N hN,sqrt_inv N hN]
    -- normalize inverse factors after changing N in remaining lhs
    field_simp [hsi.ne',hsj.ne']
    ring
  rw [ER,abs_mul,abs_mul,abs_of_pos (sw_pos N hN i),abs_of_pos (sw_pos N hN j)]
  have K : |Real.sqrt (N+i)*Real.sqrt (N+j)*smoothOp α hα (Ukeep 0 n) (lp.single 2 (n+j) 1) (n+i)-kW 0 t|≤(C/(n:ℝ)^2)/(1+|t|)^5 :=
    (le_div_iff₀ (by positivity)).2 (by simpa [mul_comm] using HHH)
  exact (mul_le_mul_of_nonneg_left K (mul_nonneg (sw_pos N hN i).le (sw_pos N hN j).le)).trans_eq (by ring)


theorem retained_ops_crit (α : ℝ)  (hα : 1/2≤α) :
    ∃ C>0,∀ᶠ n:ℕ in atTop,∀ b:ℝ,0<b→b≤X α n→
    ∃ A B:Seq→L[ℝ] Seq,
      ‖A‖≤10*Real.pi*C/(n:ℝ)^2 ∧ ‖B‖≤10*Real.pi*C/(n:ℝ)^2 ∧
      |residual 0 α hα n 0 0|≤C*omega (X α n) 0/(n:ℝ)^2 ∧
      ‖B (lp.single 2 0 1)‖≤Real.sqrt (10*Real.pi)*C*sw (X α n) 0/(n:ℝ)^2 ∧
      (∀ i j,A (lp.single 2 j 1) i=residual 0 α hα n i j) ∧
      (∀ i j,B (lp.single 2 j 1) i=
        (weight (X α n) b i/weight (X α n) b j)*residual 0 α hα n i j) := by
  obtain ⟨C,hC,H⟩:=retained_residual_bound_crit α hα
  refine ⟨C,hC,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n Hn hn b hb hbN
  let N := X α n
  have hN : 1≤N := X_ge α hα n hn
  let c := C/(n:ℝ)^2
  have hc : 0≤c := by dsimp [c];positivity
  let F := residual 0 α hα n
  obtain ⟨A,B,hA,hB,HA,HB⟩:=tail_ops N b c hN hb hbN hc F Hn
  have Hd := diagonal_bound N c hN hc F Hn
  have Hcol := column_bound N b c hN hb hbN hc F B Hn HB
  refine ⟨A,B,?_,?_,?_,?_,HA,HB⟩
  · exact hA.trans_eq (by dsimp [c];ring)
  · exact hB.trans_eq (by dsimp [c];ring)
  · exact Hd.trans_eq (by dsimp [c];ring)
  · exact Hcol.trans_eq (by dsimp [c];ring)

#print axioms retained_bound_crit
#print axioms Ukeep_smooth_crit
#print axioms Ukeep_entry_crit
#print axioms Ukeep_split_entry_crit
#print axioms retained_residual_bound_crit
#print axioms retained_ops_crit
end HilbertCriticalRetained
