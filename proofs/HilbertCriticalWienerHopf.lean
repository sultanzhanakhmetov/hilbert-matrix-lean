import HilbertCriticalExpFactor
import HilbertCriticalCoercivity
import HilbertInverseExpAction
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalWienerHopf
open OneSidedExpFactor OneSidedAlgebra OneSidedOperators TriangularFactorization LogEmbeddingHilbert LogEmbeddingFunctional LogEmbeddingHalfline LogEmbeddingAdjoint LogEmbeddingCompressionProj LogEmbeddingExpCorrection LogEmbeddingExpStrong LogEmbeddingCompressionInverse ReferenceSymbolAnalytic ReferenceSymbolSmooth HilbertReciprocalCoercivity CoerciveCompression HilbertSpectralInput OneSidedConvolution HilbertHalflineInput OneSidedWeightedKernel HilbertNegativeEigen HilbertNegativeExp OperatorExpGeneric HilbertWienerHopfInverse HilbertInverseExpAction HilbertCriticalSymbol HilbertCriticalOneSided HilbertCriticalOneSidedAlgebra HilbertCriticalExpFactor
set_option maxHeartbeats 1500000
theorem reversed_exp_crit (α : ℝ)  (hα:1/2≤α) (s:ℝ) :
    NormedSpace.exp ℝ (s • slim α hα (U 0))=Am_crit α hα s*Ap_crit α hα s := by
  rw [← split_V_crit α hα,add_comm (Vp_crit α hα),Am_crit,Ap_crit]
  exact exp_smul_split _ _ s (V_commute_crit α hα).symm


theorem halfline_inverse_crit (α : ℝ)  (hα:1/2≤α) :
    Ring.inverse (Khalf 0 α hα)=
      (posProj*Ap_crit α hα 1*posProj+negProj)*
      (posProj*Am_crit α hα 1*posProj+negProj) := by
  have HE : slim α hα (m 0)=Am_crit α hα (-1)*Ap_crit α hα (-1) := by
    have H := slim_exp_scaled α hα (U 0) (U_smooth_zero) (-1)
    have E : expSym (-1) (U 0)=m 0 := by funext u;simp [expSym,m]
    change NormedSpace.exp ℝ ((-1:ℝ) • slim α hα (U 0))=slim α hα (expSym (-1) (U 0)) at H
    rw [E] at H
    rw [← H,reversed_exp_crit α hα (-1)]
  unfold Khalf extended
  rw [HE]
  have E : ∀ A:H→L[ℝ] H,A+1-posProj=A+negProj := by intro A;rw [proj_pos_eq];abel
  rw [E]
  have hPQ : posProj+negProj=1 := by rw [add_comm,proj_add]
  exact block_inverse posProj negProj
    (Am_crit α hα (-1)) (Am_crit α hα 1)
    (Ap_crit α hα (-1)) (Ap_crit α hα 1)
    hPQ OneSidedExpFactor.pos_idem negProj_idem pos_neg_zero LogEmbeddingSmoothHS.neg_pos_zero
    (Am_triangular_crit α hα (-1)) (Am_triangular_crit α hα 1)
    (Ap_triangular_crit α hα (-1)) (Ap_triangular_crit α hα 1)
    (by simpa using Am_inverse_crit α hα (-1)) (Am_inverse_crit α hα 1)
    (by simpa using Ap_inverse_crit α hα (-1)) (Ap_inverse_crit α hα 1)


theorem negative_eigen_crit (α : ℝ)  (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    posProj (Vm_crit α hα u)=moment 0 • u := by
  apply Lp.ext
  filter_upwards [posProj_ae (Vm_crit α hα u),convOp_ae_crit α hα (vm 0) (vm_memLp 0) (vm_dom 0) u,
    hu,Lp.coeFn_smul (moment 0) u] with t h1 h2 h3 h4
  change (posProj (Vm_crit α hα u)) t=(moment 0 • u:H) t
  rw [h1,h4,Pi.smul_apply,smul_eq_mul,h3]
  by_cases ht:0≤t
  · simp only [Set.indicator_of_mem (mem_Ici.mpr ht),HilbertHalflineInput.ext]
    change Vm_crit α hα u t=moment 0*spectralU t
    change Vm_crit α hα u t=conv (vm 0) (⇑u) t at h2
    rw [h2,conv_congr _ hu,conv_apply,moment,← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz:z<0
    · have H:0≤t-z:=by linarith
      simp only [HilbertHalflineInput.ext,Set.indicator_of_mem (mem_Ici.mpr H),spectralU]
      rw [show -(t-z)/2=z/2+(-t/2) by ring,Real.exp_add]
      ring
    · simp [vm,Set.indicator_of_notMem (show z∉Iio (0:ℝ) from hz)]
  · simp [Set.indicator_of_notMem (show t∉Ici (0:ℝ) from ht),HilbertHalflineInput.ext]


theorem negative_exp_crit (α : ℝ)  (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    posProj (Am_crit α hα 1 u)=Real.exp (moment 0) • u := by
  let V:=Vm_crit α hα
  obtain ⟨HP,HN⟩:=source_projections u hu
  have HT:posProj*V=posProj*V*posProj := by
    have HZ:=pos_conv_neg_zero_crit α hα
    change posProj*V*negProj=0 at HZ
    calc
      _ = posProj*V*(posProj+negProj) := by rw [add_comm,proj_add,mul_one]
      _ = _ := by rw [mul_add,HZ,add_zero]
  have Hact (x:H):posProj (V x)=posProj (V (posProj x)) := congrArg (fun A:H→L[ℝ] H=>A x) HT
  have HE (n:ℕ):posProj ((V^n) u)=(moment 0)^n • u := by
    induction n with
    | zero=>simp [HP]
    | succ n ih=>
      rw [pow_succ',ContinuousLinearMap.mul_apply,Hact,ih,map_smul,map_smul,negative_eigen_crit α hα u hu,smul_smul,pow_succ]
  have HS : HasSum (fun n:ℕ=>((n.factorial:ℝ)⁻¹) • (V^n) u) (NormedSpace.exp ℝ V u) := by
    have Hsum := ((ContinuousLinearMap.apply ℝ H u).hasSum (NormedSpace.expSeries_summable' (𝕂:=ℝ) V).hasSum)
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=H→L[ℝ] H)) V]
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using Hsum
  have H := posProj.hasSum HS
  have H' : HasSum (fun n:ℕ=>((n.factorial:ℝ)⁻¹*(moment 0)^n) • u)
      (posProj (NormedSpace.exp ℝ V u)) := by
    convert H using 1
    funext n
    rw [map_smul,HE,smul_smul]
  have HM : HasSum (fun n:ℕ=>((n.factorial:ℝ)⁻¹*(moment 0)^n)) (Real.exp (moment 0)) := by
    rw [Real.exp_eq_exp_ℝ,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=ℝ)) (moment 0)]
    exact (NormedSpace.expSeries_summable' (𝕂:=ℝ) (moment 0)).hasSum
  have H'' := ((ContinuousLinearMap.id ℝ ℝ).smulRight u).hasSum HM
  have E := H'.unique (by simpa using H'')
  simpa only [Am_crit,one_smul,V] using E


theorem inverse_action_crit (α : ℝ)  (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    Ring.inverse (Khalf 0 α hα) u=Real.exp (moment 0) • Ap_crit α hα 1 u := by
  let A:=Ap_crit α hα 1
  let M:=Am_crit α hα 1
  obtain ⟨HP,HQ⟩:=source_projections u hu
  have Hm : posProj (M u)=Real.exp (moment 0) • u := negative_exp_crit α hα u hu
  have Hzero : negProj (A u)=0 := by
    have H:=congrArg (fun T:H→L[ℝ] H=>T u) (Ap_triangular_crit α hα 1)
    change negProj (A (posProj u))=0 at H
    rwa [HP] at H
  have HA : posProj (A u)=A u := by
    have H:=congrArg (fun T:H→L[ℝ] H=>T (A u)) proj_add
    change negProj (A u)+posProj (A u)=A u at H
    simpa only [Hzero,zero_add] using H
  rw [halfline_inverse_crit α hα]
  change (posProj*A*posProj+negProj) ((posProj*M*posProj+negProj) u)=_
  have HI:(posProj*M*posProj+negProj) u=Real.exp (moment 0) • u := by
    rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,HP,HQ,add_zero,Hm]
  rw [HI,map_smul,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,HP,HQ,add_zero,HA]

#print axioms reversed_exp_crit
#print axioms halfline_inverse_crit
#print axioms negative_eigen_crit
#print axioms negative_exp_crit
#print axioms inverse_action_crit
end HilbertCriticalWienerHopf
