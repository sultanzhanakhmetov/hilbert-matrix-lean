import HilbertCutErrorBound
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertLeadingCutoffError
open HilbertFrequencyCutoff HilbertCutErrorBound HilbertLocalProduct HilbertPolyExpIntegrable HilbertFourierIBP
set_option maxHeartbeats 1000000

noncomputable def omitC (n : ℕ) (x : ℝ) : ℂ := 1-keepC n x

theorem omitC_smooth (n m : ℕ) : ContDiff ℝ m (omitC n) :=
  contDiff_const.sub (keepC_smooth n m)

theorem const_deriv_norm (j : ℕ) (x : ℝ) : ‖iteratedDeriv j (fun _ : ℝ=>(1:ℂ)) x‖≤1 := by
  cases j with
  | zero => simp
  | succ j => rw [iteratedDeriv_succ',deriv_const']
              have E (k:ℕ) : iteratedDeriv k (fun _ : ℝ=>(0:ℂ))=fun _=>0 := by
                induction k with
                | zero=>rfl
                | succ k ih=>rw [iteratedDeriv_succ,ih,deriv_const']
              rw [E,norm_zero]
              norm_num

theorem omittedC_bound :
    ∃ B>0,∀ n≥1,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (omitC n) x‖≤B*(1+|x|)^5 := by
  obtain ⟨B,hB,H⟩:=keepC_bound
  refine ⟨1+B,by positivity,?_⟩
  intro n hn x j hj
  unfold omitC
  change ‖iteratedDeriv j ((fun _ : ℝ=>(1:ℂ))-keepC n) x‖≤_
  rw [iteratedDeriv_sub contDiffAt_const (keepC_smooth n j).contDiffAt]
  calc
    _ ≤ ‖iteratedDeriv j (fun _ : ℝ=>(1:ℂ)) x‖+‖iteratedDeriv j (keepC n) x‖ := norm_sub_le _ _
    _ ≤ 1+B*(1+|x|)^5 := add_le_add (const_deriv_norm j x) (H n hn x j hj)
    _ ≤ _ := by nlinarith [one_le_pow₀ (show 1≤1+|x| by linarith [abs_nonneg x]) (n:=5)]

theorem omit_low_local (n : ℕ) (A : ℝ→ℂ) (x : ℝ) (hx : |x| < (n:ℝ)^(1/8:ℝ)) :
    (fun y=>omitC n y*A y)=ᶠ[𝓝 x] (fun _ : ℝ=>(0:ℂ)) := by
  have H : {t:ℝ | |t| < (n:ℝ)^(1/8:ℝ)}∈𝓝 x :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hx
  filter_upwards [H] with y hy
  have Hy : |y|≤(n:ℝ)^(1/8:ℝ) := le_of_lt hy
  simp [omitC,keepC,keep_low n y Hy]

theorem frequency_power (n p : ℕ) (hn : 1≤n) (x : ℝ) (hx : (n:ℝ)^(1/8:ℝ)≤|x|) :
    (n:ℝ)^p≤(1+|x|)^(8*p) := by
  have H := pow_le_pow_left₀ (by positivity : 0≤(n:ℝ)^(1/8:ℝ)) hx 8
  have E : ((n:ℝ)^(1/8:ℝ))^8=(n:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (Nat.cast_nonneg n)]
    norm_num
  rw [E] at H
  rw [pow_mul]
  apply pow_le_pow_left₀ (Nat.cast_nonneg n)
  exact H.trans (pow_le_pow_left₀ (abs_nonneg x) (by linarith) _)

theorem omitted_jet (B D c : ℝ) (hB : 0<B) (hD : 0≤D)
    (HB : ∀ n≥1,∀ x:ℝ,∀ j≤5,‖iteratedDeriv j (omitC n) x‖≤B*(1+|x|)^5)
    (A : ℝ→ℂ) (hA : ContDiff ℝ 5 A)
    (HA : ∀ x,∀ j≤5,‖iteratedDeriv j A x‖≤D*Real.exp (-c*|x|))
    (n p : ℕ) (hn : 1≤n) (x : ℝ) (j : ℕ) (hj : j≤5) :
    ‖iteratedDeriv j (fun y=>omitC n y*A y) x‖≤
      (32*B*D/(n:ℝ)^p)*major (5+8*p) c x := by
  by_cases h : |x| < (n:ℝ)^(1/8:ℝ)
  · rw [(omit_low_local n A x h).iteratedDeriv_eq j]
    have E (k:ℕ) : iteratedDeriv k (fun _ : ℝ=>(0:ℂ))=fun _=>0 := by
      induction k with
      | zero=>rfl
      | succ k ih=>rw [iteratedDeriv_succ,ih,deriv_const']
    rw [E,norm_zero];unfold major;positivity
  have K := local_mul_deriv_bound (omitC n) A x j (omitC_smooth n j).contDiffAt
      (hA.contDiffAt.of_le (by exact_mod_cast hj))
      (B*(1+|x|)^5) (D*Real.exp (-c*|x|)) (by positivity) (by positivity)
      (fun i hi=>HB n hn x i (hi.trans hj)) (fun i hi=>HA x i (hi.trans hj))
  have H2 : (2:ℝ)^j≤32 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
  have hnp : 0<(n:ℝ)^p := by positivity
  have Hpow := frequency_power n p hn x (le_of_not_gt h)
  calc
    _ ≤ 32*(B*(1+|x|)^5)*(D*Real.exp (-c*|x|)) := K.trans (by gcongr)
    _ = (32*B*D/(n:ℝ)^p)*((n:ℝ)^p*(1+|x|)^5*Real.exp (-c*|x|)) := by field_simp
    _ ≤ _ := by
      unfold major
      rw [pow_add]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (1+|x|)^(8*p)*(1+|x|)^5 := mul_le_mul_of_nonneg_right Hpow (by positivity)
        _ = _ := by ring

theorem omitted_fourier (A : ℝ→ℂ) (hA : ContDiff ℝ 5 A) (c D : ℝ) (hc : 0<c) (hD : 0≤D)
    (HA : ∀ x,∀ j≤5,‖iteratedDeriv j A x‖≤D*Real.exp (-c*|x|)) (p : ℕ) :
    ∃ K>0,∀ n≥1,∀ T:ℝ,(1+|T|)^5*‖oscFT (fun y=>omitC n y*A y) T‖≤K/(n:ℝ)^p := by
  obtain ⟨B,hB,HB⟩:=omittedC_bound
  let I := ∫ x:ℝ,major (5+8*p) c x
  have hI : 0≤I := integral_nonneg (fun x=>by unfold major;positivity)
  let K := 1+2048*B*D*I
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro n hn T
  let f := fun y=>omitC n y*A y
  have hs : ContDiff ℝ 5 f := (omitC_smooth n 5).mul hA
  let L := 32*B*D/(n:ℝ)^p
  have H (j : ℕ) (hj : j≤5) := norm_integral_bound (iteratedDeriv j f) (5+8*p) c L hc
    (by dsimp [L];positivity) ((hs.continuous_iteratedDeriv j (by exact_mod_cast hj)).aestronglyMeasurable)
    (fun x=>omitted_jet B D c hB hD HB A hA HA n p hn x j hj)
  have HH := oscFT_decay f 5 hs (fun j hj=>(H j hj).1) T
  have H0 := (H 0 (by norm_num)).2
  rw [iteratedDeriv_zero] at H0
  have H5 := (H 5 le_rfl).2
  refine HH.trans ?_
  calc
    _ ≤ (2:ℝ)^5*(L*I+L*I) := mul_le_mul_of_nonneg_left (add_le_add H0 H5) (by positivity)
    _ = 2048*B*D*I/(n:ℝ)^p := by dsimp [L];ring
    _ ≤ _ := div_le_div_of_nonneg_right (by dsimp [K];linarith) (by positivity)

#print axioms omitted_jet
#print axioms omitted_fourier
end HilbertLeadingCutoffError
