import ScalarFourierConvolution
import LogEmbeddingFunctional

open Filter Set MeasureTheory Complex
open scoped Topology FourierTransform InnerProductSpace ENNReal
namespace LogEmbeddingFourierPoly
open ScalarFourierConvolution LogEmbeddingConv LogEmbeddingConvAll LogEmbeddingHilbert LogEmbeddingLimit LogEmbeddingFunctional
open ChebyshevDifference GreenSmoothSymbol
set_option maxHeartbeats 1000000

noncomputable def FTH (x : H) (ω : ℝ) : ℂ := FT (fun t => (x t:ℂ)) ω

theorem FT_congr {f g : ℝ→ℂ} (h : f=ᵐ[volume]g) (ω : ℝ) : FT f ω=FT g ω := by
  unfold FT twist
  apply integral_congr_ae
  filter_upwards [h] with t ht
  rw [ht]

theorem conv_complex (f g : ℝ→ℝ) (t : ℝ) :
    convC (fun u => (f u:ℂ)) (fun u => (g u:ℂ)) t=(∫ u : ℝ, f u*g (t-u):ℝ) := by
  rw [convC_apply,← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with u
  push_cast
  rfl

theorem limOp_integrable (α : ℝ) (ha : 1/2≤α) (x : H) (hx : Integrable (x:ℝ→ℝ)) :
    Integrable (limOp α ha x:ℝ→ℝ) := by
  have H := convC_integrable (fun u => (x u:ℂ)) (fun u => (g0 u:ℂ))
    (Complex.ofRealCLM.integrable_comp hx) (Complex.ofRealCLM.integrable_comp g0_integrable)
  have HE : (fun t => (limOp α ha x t:ℂ))=ᵐ[volume] convC (fun u => (x u:ℂ)) (fun u => (g0 u:ℂ)) := by
    filter_upwards [limOp_ae α ha x] with t ht
    rw [ht,conv_complex]
    unfold LogEmbeddingConv.conv k g0
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    ring
  have HH := H.congr HE.symm
  have HR := Complex.reCLM.integrable_comp HH
  simpa using HR

theorem limOp_FT (α : ℝ) (ha : 1/2≤α) (x : H) (hx : Integrable (x:ℝ→ℝ)) (ω : ℝ) :
    FTH (limOp α ha x) ω=(res ω:ℂ)*FTH x ω := by
  have HE : (fun t => (limOp α ha x t:ℂ))=ᵐ[volume] convC (fun u => (x u:ℂ)) (fun u => (g0 u:ℂ)) := by
    filter_upwards [limOp_ae α ha x] with t ht
    rw [ht,conv_complex]
    unfold LogEmbeddingConv.conv k g0
    congr 1
    apply integral_congr_ae
    filter_upwards with u
    ring
  unfold FTH
  have Hx : Integrable (fun t => (x t:ℂ)) := Complex.ofRealCLM.integrable_comp hx
  have Hg : Integrable (fun t => (g0 t:ℂ)) := Complex.ofRealCLM.integrable_comp g0_integrable
  rw [FT_congr HE,FT_conv _ _ Hx Hg,FT_g0]
  exact mul_comm _ _

theorem FTH_add (x y : H) (hx : Integrable (x:ℝ→ℝ)) (hy : Integrable (y:ℝ→ℝ)) (ω : ℝ) :
    FTH (x+y) ω=FTH x ω+FTH y ω := by
  have h1 : Integrable (twist ω (fun t => (x t:ℂ))) := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp hx)
  have h2 : Integrable (twist ω (fun t => (y t:ℂ))) := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp hy)
  unfold FTH FT
  rw [← integral_add h1 h2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_add x y] with t ht
  dsimp [twist]
  change phase ω t*(((x+y:H) t:ℝ):ℂ)=_
  rw [ht]
  change phase ω t*((x t+y t:ℝ):ℂ)=_
  push_cast
  ring

theorem FTH_sub (x y : H) (hx : Integrable (x:ℝ→ℝ)) (hy : Integrable (y:ℝ→ℝ)) (ω : ℝ) :
    FTH (x-y) ω=FTH x ω-FTH y ω := by
  have h1 : Integrable (twist ω (fun t => (x t:ℂ))) := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp hx)
  have h2 : Integrable (twist ω (fun t => (y t:ℂ))) := twist_integrable ω _ (Complex.ofRealCLM.integrable_comp hy)
  unfold FTH FT
  rw [← integral_sub h1 h2]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub x y] with t ht
  dsimp [twist]
  change phase ω t*(((x-y:H) t:ℝ):ℂ)=_
  rw [ht]
  change phase ω t*((x t-y t:ℝ):ℂ)=_
  push_cast
  ring

theorem FTH_smul (c : ℝ) (x : H) (ω : ℝ) :
    FTH (c • x) ω=(c:ℂ)*FTH x ω := by
  unfold FTH FT
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul c x] with t ht
  dsimp [twist]
  rw [ht]
  change phase ω t*((c*x t:ℝ):ℂ)=_
  push_cast
  ring

structure Mult (A : H→L[ℝ] H) (φ : ℝ→ℝ) : Prop where
  integrable_map : ∀ x : H, Integrable (x:ℝ→ℝ)→Integrable (A x:ℝ→ℝ)
  ft : ∀ x : H, Integrable (x:ℝ→ℝ)→∀ ω, FTH (A x) ω=(φ ω:ℂ)*FTH x ω

theorem Mult.one : Mult (1:H→L[ℝ] H) (fun _ => 1) := by constructor <;> simp

theorem Mult.add {A B : H→L[ℝ] H} {φ ψ : ℝ→ℝ} (ha : Mult A φ) (hb : Mult B ψ) :
    Mult (A+B) (φ+ψ) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact ((ha.integrable_map x hx).add (hb.integrable_map x hx)).congr (Lp.coeFn_add (A x) (B x)).symm
  · intro x hx ω
    rw [ContinuousLinearMap.add_apply,FTH_add _ _ (ha.integrable_map x hx) (hb.integrable_map x hx),ha.ft x hx,hb.ft x hx]
    simp only [Pi.add_apply,ofReal_add]
    ring

theorem Mult.sub {A B : H→L[ℝ] H} {φ ψ : ℝ→ℝ} (ha : Mult A φ) (hb : Mult B ψ) :
    Mult (A-B) (φ-ψ) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact ((ha.integrable_map x hx).sub (hb.integrable_map x hx)).congr (Lp.coeFn_sub (A x) (B x)).symm
  · intro x hx ω
    rw [ContinuousLinearMap.sub_apply,FTH_sub _ _ (ha.integrable_map x hx) (hb.integrable_map x hx),ha.ft x hx,hb.ft x hx]
    simp only [Pi.sub_apply,ofReal_sub]
    ring

theorem Mult.smul {A : H→L[ℝ] H} {φ : ℝ→ℝ} (ha : Mult A φ) (c : ℝ) :
    Mult (c • A) (c • φ) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact ((ha.integrable_map x hx).const_mul c).congr (Lp.coeFn_smul c (A x)).symm
  · intro x hx ω
    rw [ContinuousLinearMap.smul_apply,FTH_smul,ha.ft x hx]
    simp [Pi.smul_apply,mul_assoc]

theorem Mult.mul {A B : H→L[ℝ] H} {φ ψ : ℝ→ℝ} (ha : Mult A φ) (hb : Mult B ψ) :
    Mult (A*B) (φ*ψ) := by
  refine ⟨?_,?_⟩
  · intro x hx
    exact ha.integrable_map _ (hb.integrable_map _ hx)
  · intro x hx ω
    rw [ContinuousLinearMap.mul_apply,ha.ft _ (hb.integrable_map _ hx),hb.ft x hx]
    simp [Pi.mul_apply,mul_assoc]

theorem limOp_mult (α : ℝ) (ha : 1/2≤α) : Mult (limOp α ha) res :=
  ⟨limOp_integrable α ha,limOp_FT α ha⟩

theorem Xlim_mult (α : ℝ) (ha : 1/2≤α) : Mult (Xlim α ha) (fun ω => res ω/2-1) := by
  have H := ((limOp_mult α ha).smul (1/2)).sub Mult.one
  convert H using 1
  funext ω
  simp [div_eq_mul_inv,mul_comm]

theorem Tlim_mult (α : ℝ) (ha : 1/2≤α) (m : ℕ) :
    Mult (T (Xlim α ha) m) (fun ω => T (res ω/2-1) m) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [T] using Mult.one
  | one => simpa [T] using Xlim_mult α ha
  | more m ih₀ ih₁ =>
    have H := (((Xlim_mult α ha).mul ih₁).smul 2).sub ih₀
    have E : (2:ℝ) • (Xlim α ha*T (Xlim α ha) (m+1))=2*Xlim α ha*T (Xlim α ha) (m+1) := by
      rw [two_smul,two_mul,add_mul]
    rw [E] at H
    rw [T]
    convert H using 1
    funext ω
    simp only [T,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,smul_eq_mul]
    ring

#print axioms limOp_FT
#print axioms Xlim_mult
#print axioms Tlim_mult
end LogEmbeddingFourierPoly
