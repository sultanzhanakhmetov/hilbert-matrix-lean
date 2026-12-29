import HilbertComplexError
import HilbertWaveBasisIdentity

open Filter Set
open scoped Topology Matrix.Norms.Operator Matrix
namespace HilbertComplexSolution
open HilbertTransferMatrix HilbertExactTransfer HilbertComplexError HilbertWaveFrequency HilbertBasisResidual HilbertInverseBasisBound
set_option maxHeartbeats 1000000

noncomputable def linComb (A : HilbertInverseBasis.Mat) (a : ℝ) (i : Fin 2) : ℂ :=
  ((A i 0:ℝ):ℂ)+freqI a*((A i 1:ℝ):ℂ)

noncomputable def sol (b σ : ℝ) (k : ℕ) (a : ℝ) : ℂ :=
  phase (Real.log b) a*linComb (state b σ k a) a 0

theorem state_row_one (b σ a : ℝ) (k : ℕ)
    (h : state b σ (k+1) a=T a σ (b+k)*state b σ k a) (j : Fin 2) :
    state b σ (k+1) a 1 j=state b σ k a 0 j := by
  rw [h,T,Matrix.mul_apply,Fin.sum_univ_two]
  simp

theorem sol_recurrence (b σ a : ℝ) (k : ℕ)
    (h1 : state b σ (k+1) a=T a σ (b+k)*state b σ k a)
    (h2 : state b σ (k+2) a=T a σ (b+(k+1:ℕ))*state b σ (k+1) a) :
    sol b σ (k+2) a=
      (((dplus σ (b+(k+1:ℕ))+dminus σ (b+(k+1:ℕ))-lam a)/dplus σ (b+(k+1:ℕ)):ℝ):ℂ)*sol b σ (k+1) a+
      ((-dminus σ (b+(k+1:ℕ))/dplus σ (b+(k+1:ℕ)):ℝ):ℂ)*sol b σ k a := by
  unfold sol linComb
  rw [h2]
  simp only [T,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,Matrix.head_cons]
  rw [state_row_one b σ a k h1 0,state_row_one b σ a k h1 1]
  push_cast
  ring

theorem U_start_first (b a : ℝ) (hb : 0<b) : U b a b 0 0=1/Real.sqrt b ∧ U b a b 0 1=0 := by
  constructor <;> simp [U,u,trig,div_self hb.ne']

theorem sol_start (b σ a : ℝ) (hb : 0<b) :
    sol b σ 0 a=phase (Real.log b) a*((1/Real.sqrt b:ℝ):ℂ)*(1+error b σ a) := by
  obtain ⟨H0,H1⟩ := U_start_first b a hb
  unfold sol linComb state error
  simp only [Nat.cast_zero,add_zero,Matrix.mul_apply,Fin.sum_univ_two,H0,H1,zero_mul,add_zero,
     complexEntry_apply,Pi.one_apply,Pi.sub_apply,Matrix.sub_apply,Matrix.one_apply,if_pos rfl,show (0:Fin 2)≠1 by decide,if_false]
  push_cast
  ring

theorem real_state_recurrence (b σ a : ℝ) (k : ℕ)
    (h1 : state b σ (k+1) a=T a σ (b+k)*state b σ k a)
    (h2 : state b σ (k+2) a=T a σ (b+(k+1:ℕ))*state b σ (k+1) a) :
    dplus σ (b+(k+1:ℕ))≠0 →
    ((dplus σ (b+(k+1:ℕ)):ℝ):ℂ)*(sol b σ (k+1) a-sol b σ (k+2) a)+
    ((dminus σ (b+(k+1:ℕ)):ℝ):ℂ)*(sol b σ (k+1) a-sol b σ k a)=
    ((lam a:ℝ):ℂ)*sol b σ (k+1) a := by
  intro hd
  rw [sol_recurrence b σ a k h1 h2]
  generalize hp : dplus σ (b+(k+1:ℕ)) = p at hd ⊢
  generalize hq : dminus σ (b+(k+1:ℕ)) = q
  generalize hr : lam a = r
  push_cast
  have H : (p:ℂ)≠0 := Complex.ofReal_ne_zero.mpr hd
  field_simp [H]
  ring

#print axioms state_row_one
#print axioms sol_recurrence
#print axioms sol_start
#print axioms real_state_recurrence
end HilbertComplexSolution
