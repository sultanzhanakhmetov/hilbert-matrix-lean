import LogEmbeddingCommutator
import ChebyshevCommutator

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace ENNReal
namespace LogEmbeddingChebFull
open LogEmbeddingHilbert LogEmbeddingProjection LogEmbeddingFunctional LogEmbeddingCommutator LogEmbeddingAdjoint LogEmbeddingStrong
open GreenTraceShift GreenChebyshev ChebyshevDifference ChebyshevCommutator NuclearTrace NuclearSeries
set_option maxHeartbeats 1000000

local instance : Nontrivial H := ⟨⟨e 0 0,0,by
  intro H'
  have HH := (e_orthonormal 0).1 0
  rw [H',norm_zero] at HH
  norm_num at HH⟩⟩

theorem lift_adjoint (n : ℕ) (A : Seq→L[ℝ] Seq) : (lift n A).adjoint=lift n A.adjoint := by
  unfold lift
  rw [ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

theorem X_adjoint (α : ℝ) (ha : 1/2≤α) : (X α ha).adjoint=X α ha := by
  unfold X
  rw [map_sub,map_smul,green_adjoint]
  change _ - (ContinuousLinearMap.id ℝ Seq).adjoint = _
  rw [ContinuousLinearMap.adjoint_id]
  rfl

theorem Xlim_adjoint (α : ℝ) (ha : 1/2≤α) : (Xlim α ha).adjoint=Xlim α ha := by
  unfold Xlim
  rw [map_sub,map_smul,limOp_adjoint]
  change _ - (ContinuousLinearMap.id ℝ H).adjoint = _
  rw [ContinuousLinearMap.adjoint_id]
  rfl

theorem Xlift_adjoint (α : ℝ) (ha : 1/2≤α) (n : ℕ) : (lift n (X α ha)).adjoint=lift n (X α ha) := by
  rw [lift_adjoint,X_adjoint]

theorem lift_mul_compl (n : ℕ) (A : Seq→L[ℝ] Seq) : lift n A*(1-P n)=0 := by
  rw [mul_sub,mul_one,← lift_one,← lift_mul,mul_one,sub_self]

noncomputable def DT (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) : H→L[ℝ] H :=
  T (lift n A) m-lift n (T A m)
noncomputable def DU (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) : H→L[ℝ] H :=
  U (lift n A) m-lift n (U A m)

theorem DT_recurrence (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) :
    DT n A (m+2)=2*lift n A*DT n A (m+1)-DT n A m := by
  unfold DT
  rw [T,T,two_mul,add_mul,two_mul,add_mul,lift_sub,lift_add,lift_mul]
  noncomm_ring

theorem DU_recurrence (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) :
    DU n A (m+2)=2*lift n A*DU n A (m+1)-DU n A m := by
  unfold DU
  rw [U,U,two_mul,add_mul,two_mul,add_mul,lift_sub,lift_add,lift_mul]
  noncomm_ring

theorem complement_props (n : ℕ) (A : Seq→L[ℝ] Seq) :
    lift n A*(1-P n)=0 ∧ comm (1-P n)=0 ∧ ‖(1-P n : H→L[ℝ] H)‖≤2 := by
  refine ⟨lift_mul_compl n A,?_,?_⟩
  · rw [comm_sub,comm_one,comm_P,sub_zero]
  · have H := norm_sub_le (1:H→L[ℝ] H) (P n)
    rw [norm_one] at H
    linarith [P_norm n]

theorem DT_props (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) :
    lift n A*DT n A m=0 ∧ comm (DT n A m)=0 ∧ ‖DT n A m‖≤2 := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [DT,T,lift_one] using complement_props n A
  | one => simp [DT,T,LogEmbeddingCommutator.comm]
  | more m ih₀ ih₁ =>
    rw [DT_recurrence, mul_assoc,ih₁.1,mul_zero,zero_sub]
    exact ⟨by rw [mul_neg,ih₀.1,neg_zero],by rw [← zero_sub,comm_sub,show LogEmbeddingCommutator.comm (0:H→L[ℝ] H)=0 by simp [LogEmbeddingCommutator.comm],ih₀.2.1,sub_self],by simpa using ih₀.2.2⟩

theorem DU_props (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) :
    lift n A*DU n A m=0 ∧ comm (DU n A m)=0 ∧ ‖DU n A m‖≤2 := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [DU,U,lift_one] using complement_props n A
  | one =>
    have H : DU n A 1=0 := by simp [DU,U,two_mul,lift_add]
    rw [H]
    simp [LogEmbeddingCommutator.comm]
  | more m ih₀ ih₁ =>
    rw [DU_recurrence,mul_assoc,ih₁.1,mul_zero,zero_sub]
    exact ⟨by rw [mul_neg,ih₀.1,neg_zero],by rw [← zero_sub,comm_sub,show LogEmbeddingCommutator.comm (0:H→L[ℝ] H)=0 by simp [LogEmbeddingCommutator.comm],ih₀.2.1,sub_self],by simpa using ih₀.2.2⟩

theorem DT_strong_zero (nA : Seq→L[ℝ] Seq) (m : ℕ) (f : H) :
    Tendsto (fun n => DT n nA m f) atTop (𝓝 0) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    have H := (tendsto_const_nhds (x:=f)).sub (P_strong f)
    simpa [DT,T,lift_one] using H
  | one => simp [DT,T]
  | more m ih₀ ih₁ =>
    have E (n : ℕ) : DT n nA (m+2)= -DT n nA m := by
      rw [DT_recurrence,mul_assoc,(DT_props n nA (m+1)).1,mul_zero,zero_sub]
    simp_rw [E,ContinuousLinearMap.neg_apply]
    simpa using ih₀.neg

theorem comm_T_full (n : ℕ) (A : Seq→L[ℝ] Seq) (m : ℕ) :
    comm (T (lift n A) m)=comm (lift n (T A m)) := by
  have H := (DT_props n A m).2.1
  unfold DT at H
  rw [comm_sub,sub_eq_zero] at H
  exact H

theorem Tfull_norm (α : ℝ) (ha : 1/2≤α) (n m : ℕ) : ‖T (lift n (X α ha)) m‖≤3 := by
  rw [show T (lift n (X α ha)) m=DT n (X α ha) m+lift n (T (X α ha) m) by unfold DT; abel]
  have H := norm_add_le (DT n (X α ha) m) (lift n (T (X α ha) m))
  linarith [(DT_props n (X α ha) m).2.2,(lift_norm n (T (X α ha) m)).trans (T_norm_bound α ha m)]

theorem Ufull_norm (α : ℝ) (ha : 1/2≤α) (n m : ℕ) : ‖U (lift n (X α ha)) m‖≤(m:ℝ)+3 := by
  rw [show U (lift n (X α ha)) m=DU n (X α ha) m+lift n (U (X α ha) m) by unfold DU; abel]
  have H := norm_add_le (DU n (X α ha) m) (lift n (U (X α ha) m))
  linarith [(DU_props n (X α ha) m).2.2,(lift_norm n (U (X α ha) m)).trans (U_norm_bound α ha m)]

theorem Tfull_strong (α : ℝ) (ha : 1/2≤α) (m : ℕ) (f : H) :
    Tendsto (fun n => T (lift n (X α ha)) m f) atTop (𝓝 (T (Xlim α ha) m f)) := by
  have H := (DT_strong_zero (X α ha) m f).add (T_strong α ha m f)
  simp only [zero_add] at H
  apply H.congr
  intro n
  change (DT n (X α ha) m+lift n (T (X α ha) m)) f=_
  congr 1
  unfold DT
  abel

theorem Ufull_strong (α : ℝ) (ha : 1/2≤α) (m : ℕ) (f : H) :
    Tendsto (fun n => U (lift n (X α ha)) m f) atTop (𝓝 (U (Xlim α ha) m f)) := by
  induction m using Nat.twoStepInduction generalizing f with
  | zero => simp [U]
  | one =>
    simp only [U,two_mul,ContinuousLinearMap.add_apply]
    exact (X_strong α ha f).add (X_strong α ha f)
  | more m ih₀ ih₁ =>
    have HT := strong_mul 1 (X_norm α ha) (X_strong α ha) ih₁ f
    have HH := (HT.add HT).sub (ih₀ f)
    simp only [U,two_mul,add_mul,ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply]
    exact HH

theorem Tfull_adjoint (α : ℝ) (ha : 1/2≤α) (n m : ℕ) :
    (T (lift n (X α ha)) m).adjoint=T (lift n (X α ha)) m :=
  T_star _ (Xlift_adjoint α ha n) m

theorem Tlim_adjoint (α : ℝ) (ha : 1/2≤α) (m : ℕ) :
    (T (Xlim α ha) m).adjoint=T (Xlim α ha) m := T_star _ (Xlim_adjoint α ha) m

#print axioms comm_T_full
#print axioms Tfull_norm
#print axioms Ufull_norm
#print axioms Tfull_strong
#print axioms Ufull_strong
#print axioms Tfull_adjoint
end LogEmbeddingChebFull
