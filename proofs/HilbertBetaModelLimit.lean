import HilbertBetaModelExact

open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertBetaModelLimit
open HilbertBetaModelExact HilbertBetaModelSubstitution HilbertBetaMoments HilbertIncompleteBeta HilbertIncompleteBetaAsymptotic
set_option maxHeartbeats 1000000

theorem flip_tendsto : Tendsto (fun ε : ℝ => 1-ε) (𝓝[>] 0) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_,?_⟩
  · have H : ContinuousAt (fun ε : ℝ => 1-ε) 0 := by fun_prop
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    change 1-ε<1
    linarith [show 0<ε from hε]

theorem Tpow_limit (v : ℂ) :
    Tendsto (fun ε : ℝ => (1-(ε:ℂ))^(-v)) (𝓝[>] 0) (𝓝 1) := by
  have H : ContinuousAt (fun ε : ℝ => 1-(ε:ℂ)) 0 := by fun_prop
  have HC := H.cpow (show ContinuousAt (fun _ : ℝ => -v) 0 from continuousAt_const) (by simp [one_mem_slitPlane])
  simpa using HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))

theorem primitive_cancel (v d : ℂ) (ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (1-(ε:ℂ))^(-v)*(ε:ℂ)^(-d)*primitive v d (1-ε)=1 := by
  have hT : 0<1-ε := by linarith
  have hTC : (1-(ε:ℂ))≠0 := by
    rw [← ofReal_one,← ofReal_sub]
    exact ofReal_ne_zero.mpr hT.ne'
  have heC : (ε:ℂ)≠0 := ofReal_ne_zero.mpr he.ne'
  unfold primitive
  push_cast
  rw [sub_sub_cancel]
  calc
    _ = ((1-(ε:ℂ))^(-v)*(1-(ε:ℂ))^v)*((ε:ℂ)^(-d)*(ε:ℂ)^d) := by ring
    _ = 1 := by rw [← cpow_add _ _ hTC,← cpow_add _ _ heC,neg_add_cancel,neg_add_cancel,cpow_zero,cpow_zero,mul_one]

theorem model_oscillating_limit (v s : ℂ) (hv : 0<v.re) (hd : (s-v).re=0) (hd0 : s-v≠0) :
    Tendsto (fun ε : ℝ =>
      (∫ r in Ioo (0:ℝ) 1,model v s ε r)-
        Gamma v*Gamma (s-v)/Gamma s*(ε:ℂ)^(v-s)+1/(s-v))
      (𝓝[>] 0) (𝓝 0) := by
  let d := s-v
  let A := Gamma v*Gamma d/Gamma s
  let R := fun ε : ℝ => incBeta v d (1-ε)+primitive v d (1-ε)/d
  have HR := (incBeta_regularized_limit v d hv hd hd0).comp flip_tendsto
  have HRA : Tendsto R (𝓝[>] 0) (𝓝 A) := by
    simpa [R,A,d,Function.comp_def] using HR
  have HE : Tendsto (fun ε : ℝ => (1-(ε:ℂ))^(-v)*R ε-A) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Tpow_limit v).mul HRA).sub_const A
  have HN := HE.norm
  simp only [norm_zero] at HN
  have Hzero : Tendsto (fun ε : ℝ => (ε:ℂ)^(-d)*((1-(ε:ℂ))^(-v)*R ε-A)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero_norm' _ HN
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [norm_mul,norm_cpow_eq_rpow_re_of_pos he,neg_re,show d.re=0 from hd,neg_zero,Real.rpow_zero,one_mul]
  apply Hzero.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε he he1
  have E1 : v-s= -d := by dsimp [d];ring
  have E2 := primitive_cancel v d ε he he1
  rw [model_integral v s ε he he1,E1]
  change (ε:ℂ)^(-d)*((1-(ε:ℂ))^(-v)*R ε-A)=
    (1-(ε:ℂ))^(-v)*(ε:ℂ)^(-d)*incBeta v d (1-ε)-A*(ε:ℂ)^(-d)+1/d
  dsimp only [R]
  field_simp [show d≠0 from hd0]
  linear_combination E2

#print axioms flip_tendsto
#print axioms Tpow_limit
#print axioms primitive_cancel
#print axioms model_oscillating_limit
end HilbertBetaModelLimit
