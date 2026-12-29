import HilbertComplexError

open Filter Set
open scoped Topology Matrix.Norms.Operator ComplexConjugate
namespace HilbertWaveSymmetry
open HilbertInverseBasisBound HilbertInverseBasis HilbertBasisResidual HilbertRealResidual HilbertTransferDefectBound HilbertTransferMatrix HilbertExactTransfer HilbertTailProducts HilbertJetProducts HilbertJetUniform HilbertJetLimitError HilbertComplexError HilbertReciprocalSinc
set_option maxHeartbeats 1000000

theorem trig_even (d : Bool) (L a : ℝ) : trig d L (-a)=trig d L a := by
  cases d <;> simp [trig,neg_mul,Real.cos_neg,Real.sinc_neg]

theorem u_even (d : Bool) (b a X : ℝ) : u d b (-a) X=u d b a X := by unfold u; rw [trig_even]

theorem residual_even (d : Bool) (b a σ X : ℝ) (hX : 2≤X) :
    HilbertTransferDefectBound.residual d b σ X (-a)=HilbertTransferDefectBound.residual d b σ X a := by
  cases d
  · change reResidual b σ X (-a)=reResidual b σ X a
    rw [real_residual_eq b (-a) σ X hX,real_residual_eq b a σ X hX]
    simp_rw [u_even]
    ring
  · change divResidual b σ X (-a)=divResidual b σ X a
    rw [divided_residual_eq b (-a) σ X hX,divided_residual_eq b a σ X hX]
    simp_rw [u_even]
    ring

theorem inverse_entry_even (d : Bool) (Y h L a : ℝ) :
    invEntry d Y h L (-a)=invEntry d Y h L a := by
  unfold invEntry
  rw [trig_even,neg_mul,recipSinc,recipSinc,Real.sinc_neg]

theorem inverseBasis_even (X L h a : ℝ) : inverseBasis X L h (-a)=inverseBasis X L h a := by
  unfold inverseBasis
  simp_rw [inverse_entry_even]

theorem transferEntry_even (d : Bool) (b a σ X : ℝ) (hX : 2≤X) :
    transferEntry d b σ X (0:Fin 2) (-a)=transferEntry d b σ X 0 a ∧
    transferEntry d b σ X (1:Fin 2) (-a)=transferEntry d b σ X 1 a := by
  constructor <;> unfold transferEntry <;> dsimp <;> rw [inverseBasis_even,residual_even d b a σ X hX]

theorem D_even (b a σ X : ℝ) (hX : 2≤X) : D b (-a) σ X=D b a σ X := by
  unfold D
  rw [(transferEntry_even false b a σ X hX).1,(transferEntry_even false b a σ X hX).2,
      (transferEntry_even true b a σ X hX).1,(transferEntry_even true b a σ X hX).2]

theorem pref_even (E : ℕ→ℝ→Mat) (a : ℝ) (h : ∀ n, E n (-a)=E n a) (n : ℕ) :
    pref E n (-a)=pref E n a := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pref,ih,h n]

theorem P_even (b σ a : ℝ) (hb : 2≤b) (k : ℕ) : P b σ k (-a)=P b σ k a := by
  let E := invDefects (shift (Dseq b σ) k)
  have HE (n : ℕ) : E n (-a)=E n a := by
    change Ring.inverse (1+D b (-a) σ (b+(k+n:ℕ)))-1=Ring.inverse (1+D b a σ (b+(k+n:ℕ)))-1
    rw [D_even b a σ _ (by linarith [Nat.cast_nonneg (α:=ℝ) (k+n)])]
  change prefLimit E 0 (-a)=prefLimit E 0 a
  unfold prefLimit
  simp only [iteratedDeriv_zero]
  simp_rw [pref_even E a HE]

theorem error_symmetry (b σ a : ℝ) (hb : 2≤b) :
    error b σ (-a)=conj (error b σ a) := by
  unfold error
  simp only [complexEntry_apply,Pi.sub_apply,Pi.one_apply,Matrix.sub_apply,P_even b σ a hb,freqI]
  push_cast
  simp [map_add,map_mul,map_sub,Complex.conj_ofReal,Complex.conj_I]

#print axioms D_even
#print axioms P_even
#print axioms error_symmetry
end HilbertWaveSymmetry
