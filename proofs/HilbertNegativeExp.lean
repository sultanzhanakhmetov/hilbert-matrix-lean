import HilbertNegativeEigen
import OperatorExpGeneric
open Filter Set MeasureTheory NormedSpace
open scoped Topology ENNReal InnerProductSpace
namespace HilbertNegativeExp
open HilbertNegativeEigen HilbertSpectralInput OneSidedExpFactor OneSidedAlgebra OneSidedOperators
  LogEmbeddingHilbert LogEmbeddingHalfline OperatorExpGeneric
set_option maxHeartbeats 1500000

theorem negative_exp (a α:ℝ) (ha:0<a) (hα:1/2≤α) (u:H)
    (hu:⇑u=ᵐ[volume]HilbertHalflineInput.ext spectralU) :
    posProj (Am a α ha hα 1 u)=Real.exp (moment a) • u := by
  let V:=Vm a α ha hα
  obtain ⟨HP,HN⟩:=source_projections u hu
  have HT:posProj*V=posProj*V*posProj := by
    have HZ:=pos_conv_neg_zero a α ha hα
    change posProj*V*negProj=0 at HZ
    calc
      _ = posProj*V*(posProj+negProj) := by rw [add_comm,proj_add,mul_one]
      _ = _ := by rw [mul_add,HZ,add_zero]
  have Hact (x:H):posProj (V x)=posProj (V (posProj x)) := congrArg (fun A:H→L[ℝ] H=>A x) HT
  have HE (n:ℕ):posProj ((V^n) u)=(moment a)^n • u := by
    induction n with
    | zero=>simp [HP]
    | succ n ih=>
      rw [pow_succ',ContinuousLinearMap.mul_apply,Hact,ih,map_smul,map_smul,negative_eigen a α ha hα u hu,smul_smul,pow_succ]
  have HS : HasSum (fun n:ℕ=>((n.factorial:ℝ)⁻¹) • (V^n) u) (NormedSpace.exp ℝ V u) := by
    have Hsum := ((ContinuousLinearMap.apply ℝ H u).hasSum (NormedSpace.expSeries_summable' (𝕂:=ℝ) V).hasSum)
    rw [congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=H→L[ℝ] H)) V]
    simpa only [ContinuousLinearMap.apply_apply,ContinuousLinearMap.smul_apply] using Hsum
  have H := posProj.hasSum HS
  have H' : HasSum (fun n:ℕ=>((n.factorial:ℝ)⁻¹*(moment a)^n) • u)
      (posProj (NormedSpace.exp ℝ V u)) := by
    convert H using 1
    funext n
    rw [map_smul,HE,smul_smul]
  have HM : HasSum (fun n:ℕ=>((n.factorial:ℝ)⁻¹*(moment a)^n)) (Real.exp (moment a)) := by
    rw [Real.exp_eq_exp_ℝ,congrFun (NormedSpace.exp_eq_tsum (𝕂:=ℝ) (𝔸:=ℝ)) (moment a)]
    exact (NormedSpace.expSeries_summable' (𝕂:=ℝ) (moment a)).hasSum
  have H'' := ((ContinuousLinearMap.id ℝ ℝ).smulRight u).hasSum HM
  have E := H'.unique (by simpa using H'')
  simpa only [Am,one_smul,V] using E

#print axioms negative_exp
end HilbertNegativeExp
