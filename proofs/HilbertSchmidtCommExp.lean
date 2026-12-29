import HilbertSchmidtSeries
import NuclearExpCommutator

open Filter Set
open scoped InnerProductSpace Topology
namespace HilbertSchmidtCommExp
open HilbertSchmidtCore HilbertSchmidtNorm HilbertSchmidtAdjoint HilbertSchmidtSeries
open NuclearExpCommutator
set_option maxHeartbeats 1800000
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] [Nontrivial V]
variable {ι : Type}

noncomputable def comm (P A : V→L[ℝ] V) := P*A-A*P

theorem comm_pow_HS (b : HilbertBasis ι ℝ V) (P A : V→L[ℝ] V)
    (h : IsHS b (comm P A)) (K C : ℝ) (hK : 1≤K) (hA : ‖A‖≤K)
    (hC : hsNorm b (comm P A)≤C) (n : ℕ) :
    IsHS b (comm P (A^(n+1))) ∧ hsNorm b (comm P (A^(n+1)))≤((n:ℝ)+1)*K^n*C := by
  have hC0 : 0≤C := (hsNorm_nonneg b _).trans hC
  have hK0 : 0≤K := by linarith
  induction n with
  | zero => simpa using And.intro h hC
  | succ n ih =>
    have E : comm P (A^(n+1+1))=comm P (A^(n+1))*A+A^(n+1)*comm P A := by
      unfold comm
      rw [pow_succ _ (n+1)]
      noncomm_ring
    rw [E]
    have h1 := hs_right b _ A ih.1
    have h2 := hs_left b _ (A^(n+1)) h
    refine ⟨hs_add b _ _ h1 h2,?_⟩
    have H1 := (hsNorm_right b _ A ih.1).trans (mul_le_mul hA ih.2 (hsNorm_nonneg _ _) hK0)
    have H2 := (hsNorm_left b _ (A^(n+1)) h).trans
      (mul_le_mul ((norm_pow_le _ _).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)) hC (hsNorm_nonneg _ _) (pow_nonneg hK0 _))
    calc
      _ ≤ hsNorm b (comm P (A^(n+1))*A)+hsNorm b (A^(n+1)*comm P A) := hsNorm_add b _ _ h1 h2
      _ ≤ K*(((n:ℝ)+1)*K^n*C)+K^(n+1)*C := add_le_add H1 H2
      _ = _ := by push_cast; rw [pow_succ]; ring

theorem comm_exp_series (P A : V→L[ℝ] V) (s : ℝ) :
    comm P (NormedSpace.exp ℝ (s • A))=∑' n : ℕ, cf s (n+1) • comm P (A^(n+1)) := by
  have h := exp_summable A s
  let f := fun n : ℕ => cf s n • A^n
  have hs : Summable (fun n => P*f n-f n*P) := (h.mul_left P).sub (h.mul_right P)
  unfold comm
  rw [exp_tsum A s,← h.tsum_mul_left,← h.tsum_mul_right,← Summable.tsum_sub (h.mul_left P) (h.mul_right P),hs.tsum_eq_zero_add]
  have E : P*f 0-f 0*P=0 := by simp [f,cf]
  rw [E,zero_add]
  apply tsum_congr
  intro n
  change P*(cf s (n+1) • A^(n+1))-(cf s (n+1) • A^(n+1))*P=_
  ext x
  simp [ContinuousLinearMap.mul_apply,map_smul,smul_sub]

theorem comm_exp_bound (b : HilbertBasis ι ℝ V) (P A : V→L[ℝ] V)
    (h : IsHS b (comm P A)) (K C : ℝ) (hK : 1≤K) (hA : ‖A‖≤K)
    (hC : hsNorm b (comm P A)≤C) (s : ℝ) (hs : |s|≤1) :
    IsHS b (comm P (NormedSpace.exp ℝ (s • A))) ∧
      hsNorm b (comm P (NormedSpace.exp ℝ (s • A)))≤C*(∑' n : ℕ,K^n/(n.factorial:ℝ)) := by
  have hC0 : 0≤C := (hsNorm_nonneg b _).trans hC
  let f := fun n : ℕ => cf s (n+1) • comm P (A^(n+1))
  have hf : Summable f := by
    have H := (summable_nat_add_iff 1).mpr (exp_summable A s)
    have H' := (H.mul_left P).sub (H.mul_right P)
    apply H'.congr
    intro n
    change P*(cf s (n+1) • A^(n+1))-(cf s (n+1) • A^(n+1))*P=_
    ext x
    simp [comm,f,ContinuousLinearMap.mul_apply,map_smul,smul_sub]
  have hb (n : ℕ) := comm_pow_HS b P A h K C hK hA hC n
  have hfHS (n : ℕ) : IsHS b (f n) := hs_smul b _ (hb n).1 _
  let d := fun n : ℕ => C*(K^n/(n.factorial:ℝ))
  have hd : Summable d := (Real.summable_pow_div_factorial K).mul_left C
  have hbd (n : ℕ) : hsNorm b (f n)≤d n := by
    unfold f d
    rw [hsNorm_smul b _ (hb n).1]
    have H := mul_le_mul_of_nonneg_left (hb n).2 (abs_nonneg (cf s (n+1)))
    refine H.trans ?_
    have E : |cf s (n+1)| * ((n:ℝ)+1) = |s| * |cf s n| := by
      have HE := congrArg abs (cf_succ s n)
      rwa [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0≤(n:ℝ)+1)] at HE
    rw [← mul_assoc,← mul_assoc,E,cf_abs]
    have Hs : |s| * |s|^n≤1 := mul_le_one₀ hs (by positivity) (pow_le_one₀ (abs_nonneg _) hs)
    have HM : 0≤K^n*C/(n.factorial:ℝ) := by positivity
    calc
      _ = (|s| * |s|^n)*(K^n*C/(n.factorial:ℝ)) := by ring
      _ ≤ 1*(K^n*C/(n.factorial:ℝ)) := mul_le_mul_of_nonneg_right Hs HM
      _ = _ := by ring
  rw [comm_exp_series P A s]
  change IsHS b (∑' n,f n) ∧ hsNorm b (∑' n,f n)≤_
  have H := hs_series b f hf hfHS d hd hbd
  refine ⟨H,?_⟩
  rw [← columns_norm b _ H,columns_series b f hf hfHS d hd hbd]
  have HS : Summable (fun n => ‖columns b (f n) (hfHS n)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by rw [columns_norm]; exact hbd n) hd
  refine (norm_tsum_le_tsum_norm HS).trans ?_
  rw [← tsum_mul_left]
  exact HS.tsum_le_tsum (fun n => by rw [columns_norm]; exact hbd n) hd

#print axioms comm_exp_bound
end HilbertSchmidtCommExp
