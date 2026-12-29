import HilbertCriticalKernel
import HilbertInverseRegularityUniform
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalRegularity
open HilbertInverseRegularityUniform HilbertInverseRegularity HilbertHalflineInput HilbertKWSymmetricBounds HilbertGreenConvolutionDeriv HilbertGreenSplitIdentity HilbertGreenDerivativeBound HilbertSmoothConvolutionDerivative HilbertKernelRegularity HilbertRetainedTail HilbertHalflinePointwiseDecay HilbertExpInputL1 HilbertWFlat HilbertHalflineUniformDecay HilbertCriticalKernel
set_option maxHeartbeats 1500000
theorem kW_deriv_abs_decay_crit (r : ℝ)  (hr : 0<r) (hr' : r<1/2) (m : ℕ) :
    ∃ C>0,∀ t:ℝ,|iteratedDeriv m (kW 0) t|≤C*Real.exp (-r*|t|) := by
  obtain ⟨C,hC,H⟩:=kW_deriv_decay 0 r hr hr' m
  refine ⟨C,hC,?_⟩
  intro t
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h];exact H t h
  · have E : (fun x:ℝ=>kW 0 (-x))=kW 0 := funext (fun x=>kW_even_crit x)
    have D := congrArg (fun f:ℝ→ℝ=>iteratedDeriv m f t) E
    change iteratedDeriv m (fun x=>kW 0 (-x)) t=iteratedDeriv m (kW 0) t at D
    rw [iteratedDeriv_comp_neg] at D
    rw [← D,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonpos h]
    exact H (-t) (by linarith)


theorem conv_kW_derivative_crit  (z : ℝ→ℝ) (hz : Integrable z) (m : ℕ) (t : ℝ) :
    HasDerivAt (conv (iteratedDeriv m (kW 0)) z)
      (conv (iteratedDeriv (m+1) (kW 0)) z t) t := by
  obtain ⟨C,hC,H⟩:=kW_deriv_abs_decay_crit (1/4) (by norm_num) (by norm_num) m
  obtain ⟨D,hD,HD⟩:=kW_deriv_abs_decay_crit (1/4) (by norm_num) (by norm_num) (m+1)
  have hcont : Continuous (iteratedDeriv m (kW 0)) := (kW_smooth 0 m).continuous_iteratedDeriv m (by simp)
  have hcont1 : Continuous (iteratedDeriv (m+1) (kW 0)) := (kW_smooth 0 (m+1)).continuous_iteratedDeriv (m+1) (by simp)
  have Hdiff : Differentiable ℝ (iteratedDeriv m (kW 0)) :=
    (kW_smooth 0 (m+1)).differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_self m)
  apply conv_derivative _ _ z hcont hcont1 (fun x=>by
    rw [iteratedDeriv_succ]
    exact (Hdiff x).hasDerivAt) C D hC.le hD.le _ _ hz t
  · intro x;exact (H x).trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))
  · intro x;exact (HD x).trans (mul_le_of_le_one_right hD.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg x])))


theorem regularity_uniform_crit (δ η D : ℝ)  (hδ : 0<δ) (hδ' : δ≤1/8) (hη : δ<η) (hD : 0≤D) (R : ℝ) (hR : 0≤R) :
    ∃ C>0,∀ (u u1 u2 q : ℝ→ℝ) (hq : Continuous q)
    (U : ∀ t≥0,|u t|≤D*Real.exp (-η*t) ∧ |u1 t|≤D*Real.exp (-η*t) ∧ |u2 t|≤D*Real.exp (-η*t))
    (Hu : ∀ t≥0,HasDerivWithinAt u (u1 t) (Ici 0) t)
    (Hu1 : ∀ t≥0,HasDerivWithinAt u1 (u2 t) (Ici 0) t)
    (Hq : MemLp (HilbertHalflineInput.ext q) 2 volume)
    (HW : MemLp (fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext q t) 2 volume)
    (HN : eLpNorm (fun t=>Real.exp (δ*max 0 t)*HilbertHalflineInput.ext q t) 2 volume≤ENNReal.ofReal R)
    (HE : ∀ t≥0,q t+(∫ v in Ici (0:ℝ),kernel 0 (t-v)*q v)=u t),
    ∃ q1 q2:ℝ→ℝ,
      (∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t) ∧
      (∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t) ∧
      (∀ t≥0,|q t|≤C*Real.exp (-δ*t) ∧ |q1 t|≤C*Real.exp (-δ*t) ∧ |q2 t|≤C*Real.exp (-δ*t)) := by
  have WD (m:ℕ) : ∃ M≥0,∀ (z:ℝ→ℝ),MemLp z 2 volume →
      MemLp (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume →
      eLpNorm (fun t=>Real.exp (δ*max 0 t)*z t) 2 volume≤ENNReal.ofReal R →
      ∀ t:ℝ,|∫ v in Ici (0:ℝ),iteratedDeriv m (kW 0) (t-v)*z v|≤M*Real.exp (-δ*t) := by
    obtain ⟨C,hC,HC⟩:=kW_deriv_abs_decay_crit (1/4) (by norm_num) (by norm_num) m
    have hc := (kW_smooth 0 m).continuous_iteratedDeriv m (by simp)
    let K:=(weighted_mem _ hc.aestronglyMeasurable (1/4) δ C hδ.le (by linarith) hC.le HC).2
    refine ⟨‖K.toLp _‖*R,by positivity,?_⟩
    intro z hz hzW hzN t
    exact uniform_decay _ z hc.aestronglyMeasurable δ (1/4) C hδ (by linarith) hC.le HC R hR hz hzW hzN t
  obtain ⟨M0,h0,HD0⟩:=WD 0
  obtain ⟨M1,h1,HD1⟩:=WD 1
  obtain ⟨M2,h2,HD2⟩:=WD 2
  have gcont : Continuous (fun t:ℝ=>Real.exp (-|t|/2)) := by fun_prop
  have gdecay (t:ℝ) : |Real.exp (-|t|/2)|≤1*Real.exp (-(1/2:ℝ)*|t|) := by
    rw [abs_of_pos (Real.exp_pos _)];simp only [one_mul];apply Real.exp_le_exp.mpr;linarith
  let Kg:=(weighted_mem _ gcont.aestronglyMeasurable (1/2) δ 1 hδ.le (by linarith) (by norm_num) gdecay).2
  let L:=‖Kg.toLp _‖*R
  have hL : 0≤L := by dsimp [L];positivity
  have hC0 : 0≤C0 0 := by unfold C0;positivity
  let Q:=D+M0+C0 0*L
  have hQ : 0≤Q := by dsimp [Q];positivity
  let Q1:=D+M1+C0 0*(L/2)
  let Q2:=D+M2+C0 0*(L/4+Q)
  have hQ1 : 0≤Q1 := by dsimp [Q1];positivity
  have hQ2 : 0≤Q2 := by dsimp [Q2];positivity
  refine ⟨1+Q+Q1+Q2,by positivity,?_⟩
  intro u u1 u2 q hq U Hu Hu1 Hq HW HN HE
  let z:=HilbertHalflineInput.ext q
  have HZi := (weighted_halfline_input z δ hδ HW).2
  change Integrable (HilbertHalflineInput.ext z) at HZi
  rw [show HilbertHalflineInput.ext z=z from ext_idem q] at HZi
  have hqi : IntegrableOn q (Ici 0) := by
    rw [← integrable_indicator_iff measurableSet_Ici]
    exact HZi
  let W:=fun m:ℕ=>conv (iteratedDeriv m (kW 0)) z
  let g:=G q (b q)
  let g1:=G1 q (b q)
  let q1:=fun t=>u1 t-W 1 t+C0 0*g1 t
  let q2:=fun t=>u2 t-W 2 t+C0 0*(g t/4-q t)
  have Hqform (t:ℝ) (ht:0≤t) : q t=u t-W 0 t+C0 0*g t := by
    have H := HE t ht
    have HI : (∫ v in Ici (0:ℝ),kernel 0 (t-v)*q v)=W 0 t-C0 0*g t := by
      unfold kernel
      have H1 : IntegrableOn (fun v:ℝ=>kW 0 (t-v)*q v) (Ici 0) := by
        obtain ⟨C,hC,HC⟩:=kW_deriv_abs_decay_crit (1/4) (by norm_num) (by norm_num) 0
        apply (hqi.norm.const_mul C).mono' (((kW_smooth 0 0).continuous.comp (by fun_prop : Continuous (fun v:ℝ=>t-v))).mul hq).aestronglyMeasurable
        filter_upwards with v
        rw [Real.norm_eq_abs,abs_mul,Real.norm_eq_abs]
        have HH : |kW 0 (t-v)|≤C*Real.exp (-(1/4:ℝ)*|t-v|) := by simpa only [iteratedDeriv_zero] using HC (t-v)
        exact mul_le_mul_of_nonneg_right (HH.trans (mul_le_of_le_one_right hC.le (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t-v)])))) (abs_nonneg _)
      have H2 : IntegrableOn (fun v:ℝ=>Real.exp (-|t-v|/2)*q v) (Ici 0) := by
        apply hqi.norm.mono' ((by fun_prop : Continuous (fun v:ℝ=>Real.exp (-|t-v|/2)*q v)).aestronglyMeasurable)
        filter_upwards with v
        rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t-v)]))
      have E : (fun v:ℝ=>(kW 0 (t-v)-C0 0*Real.exp (-|t-v|/2))*q v)=
          fun v=>kW 0 (t-v)*q v-C0 0*(Real.exp (-|t-v|/2)*q v) := by funext v;ring
      rw [E,integral_sub H1 (H2.const_mul _),integral_const_mul]
      dsimp [W,g,b]
      rw [iteratedDeriv_zero,conv_ext_eq,← green_split q hq hqi t ht]
      rfl
    rw [HI] at H
    linarith
  have Hq1 (t:ℝ) (ht:0≤t) : HasDerivWithinAt q (q1 t) (Ici 0) t := by
    have HW0 := (conv_kW_derivative_crit z HZi 0 t).hasDerivWithinAt (s:=Ici (0:ℝ))
    have HG := (G_deriv q hq (b q) t).hasDerivWithinAt (s:=Ici (0:ℝ))
    have H := ((Hu t ht).sub HW0).add (HG.const_mul (C0 0))
    exact H.congr (fun s hs=> Hqform s hs) (Hqform t ht)
  have Hq2 (t:ℝ) (ht:0≤t) : HasDerivWithinAt q1 (q2 t) (Ici 0) t := by
    have HW1 := (conv_kW_derivative_crit z HZi 1 t).hasDerivWithinAt (s:=Ici (0:ℝ))
    have HG := (G_second q hq (b q) t).hasDerivWithinAt (s:=Ici (0:ℝ))
    exact ((Hu1 t ht).sub HW1).add (HG.const_mul (C0 0))
  have Wbound (m:ℕ) (M:ℝ) (HH:∀ t:ℝ,|∫ v in Ici (0:ℝ),iteratedDeriv m (kW 0) (t-v)*z v|≤M*Real.exp (-δ*t)) :
      ∀ t:ℝ,|W m t|≤M*Real.exp (-δ*t) := by
    intro t
    dsimp [W]
    rw [conv_ext_eq]
    have E : (∫ v in Ici (0:ℝ),iteratedDeriv m (kW 0) (t-v)*z v)=∫ v in Ici (0:ℝ),iteratedDeriv m (kW 0) (t-v)*q v := by
      apply setIntegral_congr_fun measurableSet_Ici
      intro v hv
      simp [z,HilbertHalflineInput.ext,Set.indicator_of_mem hv]
    simpa only [E] using HH t
  have H0:=Wbound 0 M0 (HD0 z Hq HW HN)
  have H1:=Wbound 1 M1 (HD1 z Hq HW HN)
  have H2:=Wbound 2 M2 (HD2 z Hq HW HN)
  have HabsZ : MemLp (fun t=>|z t|) 2 volume := by simpa only [Real.norm_eq_abs] using Hq.norm
  have HabsW : MemLp (fun t=>Real.exp (δ*max 0 t)*|z t|) 2 volume := by
    simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using HW.norm
  have HabsN : eLpNorm (fun t=>Real.exp (δ*max 0 t)*|z t|) 2 volume≤ENNReal.ofReal R := by
    have E : (fun t=>Real.exp (δ*max 0 t)*|z t|)=(fun t=>‖Real.exp (δ*max 0 t)*z t‖) := by
      funext t
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [E,eLpNorm_norm]
    exact HN
  have HL := uniform_decay (fun t=>Real.exp (-|t|/2)) (fun t=>|z t|) gcont.aestronglyMeasurable δ (1/2) 1 hδ (by linarith) (by norm_num) gdecay R hR HabsZ HabsW HabsN
  have HGabs (t:ℝ) (ht:0≤t) : green (fun s=>|q s|) t≤L*Real.exp (-δ*t) := by
    have H:=HL t
    have E : (∫ v in Ici (0:ℝ),Real.exp (-|t-v|/2)*|z v|)=green (fun s=>|q s|) t := by
      unfold green
      apply setIntegral_congr_fun measurableSet_Ici
      intro v hv
      simp [z,HilbertHalflineInput.ext,Set.indicator_of_mem hv]
    rw [E] at H
    exact (le_abs_self _).trans H
  have HG (t:ℝ) (ht:0≤t) : |g t|≤L*Real.exp (-δ*t) := by
    dsimp [g,b]
    rw [← green_split q hq hqi t ht,green,← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have E : ∫ v in Ici (0:ℝ),‖Real.exp (-|t-v|/2)*q v‖=green (fun s=>|q s|) t := by
      unfold green
      apply integral_congr_ae
      filter_upwards with v
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    rw [E]
    exact HGabs t ht
  have HG1 (t:ℝ) (ht:0≤t) : |g1 t|≤(L/2)*Real.exp (-δ*t) := by
    exact (G1_bound q hq hqi t ht).trans ((mul_le_mul_of_nonneg_left (HGabs t ht) (by norm_num : 0≤(1/2:ℝ))).trans_eq (by ring))
  have Hup (t:ℝ) (ht:0≤t) : Real.exp (-η*t)≤Real.exp (-δ*t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have Hq0 (t:ℝ) (ht:0≤t) : |q t|≤Q*Real.exp (-δ*t) := by
    rw [Hqform t ht]
    refine ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)).trans ?_
    rw [abs_mul,abs_of_nonneg hC0]
    have H := (U t ht).1.trans (mul_le_mul_of_nonneg_left (Hup t ht) hD)
    exact (add_le_add (add_le_add H (H0 t)) (mul_le_mul_of_nonneg_left (HG t ht) hC0)).trans_eq (by dsimp [Q];ring)
  refine ⟨q1,q2,Hq1,Hq2,?_⟩
  intro t ht
  have H1u := (U t ht).2.1.trans (mul_le_mul_of_nonneg_left (Hup t ht) hD)
  have H2u := (U t ht).2.2.trans (mul_le_mul_of_nonneg_left (Hup t ht) hD)
  have J1 : |q1 t|≤Q1*Real.exp (-δ*t) := by
    dsimp [q1]
    refine ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)).trans ?_
    rw [abs_mul,abs_of_nonneg hC0]
    exact (add_le_add (add_le_add H1u (H1 t)) (mul_le_mul_of_nonneg_left (HG1 t ht) hC0)).trans_eq (by dsimp [Q1];ring)
  have J2 : |q2 t|≤Q2*Real.exp (-δ*t) := by
    dsimp [q2]
    refine ((abs_add_le _ _).trans (add_le_add_right (abs_sub _ _) _)).trans ?_
    rw [abs_mul,abs_of_nonneg hC0]
    have JB : |g t/4-q t|≤(L/4+Q)*Real.exp (-δ*t) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_div,abs_of_nonneg (by norm_num : 0≤(4:ℝ))]
      exact (add_le_add (div_le_div_of_nonneg_right (HG t ht) (by norm_num)) (Hq0 t ht)).trans_eq (by ring)
    exact (add_le_add (add_le_add H2u (H2 t)) (mul_le_mul_of_nonneg_left JB hC0)).trans_eq (by dsimp [Q2];ring)
  exact ⟨(Hq0 t ht).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)),
    J1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)),
    J2.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _))⟩


#print axioms kW_deriv_abs_decay_crit
#print axioms conv_kW_derivative_crit
#print axioms regularity_uniform_crit
end HilbertCriticalRegularity
