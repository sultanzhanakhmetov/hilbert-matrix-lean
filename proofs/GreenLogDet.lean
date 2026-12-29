import FiniteLogDet

open NuclearTrace NuclearSeries GreenTraceShift GreenTruncation GreenFiniteTrace FiniteLogDet
open Matrix Finset Filter
open scoped Topology InnerProductSpace ENNReal
namespace GreenLogDet
open HilbertOscillations
variable {n : ℕ}

local instance : Nontrivial Seq := ⟨⟨w 0,0,by
  intro H
  have HH := congrArg (fun x : Seq => x 0) H
  simpa [w_apply] using HH⟩⟩

noncomputable def emb (u : Fin n → ℝ) : Seq := ∑ i, lp.single 2 i.val (u i)

theorem emb_apply (u : Fin n → ℝ) (i : Fin n) : emb u i.val=u i := by
  unfold emb
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    have H : i.val≠j.val := fun h => hj (Fin.ext h.symm)
    simp [H]
  · simp

theorem emb_apply_out (u : Fin n → ℝ) (i : ℕ) (h : n ≤ i) : emb u i=0 := by
  unfold emb
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.single_apply]
  apply Finset.sum_eq_zero
  intro j _
  have H : i≠j.val := by have := j.isLt; omega
  simp [H]

theorem emb_smul (u : Fin n → ℝ) (r : ℝ) : emb (r • u)=r • emb u := by
  unfold emb
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← lp.single_smul]
  rfl

theorem emb_injective : Function.Injective (emb (n:=n)) := by
  intro u v h
  funext i
  have H := congrArg (fun x : Seq => x i.val) h
  simpa only [emb_apply] using H

theorem finiteOp_emb (α : ℝ) (u : Fin n → ℝ) : finiteOp α n (emb u)=emb (R n α *ᵥ u) := by
  apply Subtype.ext
  funext i
  change finiteOp α n (emb u) i = emb (R n α *ᵥ u) i
  have E : finiteOp α n (emb u) i = ∑ j : Fin n, u j * finiteOp α n (lp.single 2 j.val (1:ℝ)) i := by
    rw [emb,map_sum]
    simp only [lp.coeFn_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    have H : lp.single (E:=fun _ : ℕ => ℝ) 2 j.val (u j)=u j • lp.single 2 j.val (1:ℝ) := by
      rw [← lp.single_smul]; simp
    rw [H,map_smul]
    rfl
  rw [E]
  by_cases hi : i < n
  · let k : Fin n := ⟨i,hi⟩
    change _=emb (R n α *ᵥ u) k.val
    rw [emb_apply]
    change _=∑ j, R n α k j*u j
    apply Finset.sum_congr rfl
    intro j _
    rw [show i=k.val by rfl,finiteOp_entry]
    ring
  · rw [emb_apply_out _ _ (by omega)]
    apply Finset.sum_eq_zero
    intro j _
    rw [finiteOp_zero_row α n i j (by omega),mul_zero]

theorem R_hermitian (α : ℝ) (n : ℕ) : (R n α).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,R_apply]
  apply Finset.sum_congr rfl
  intro k _
  simp only [and_comm]

theorem R_eigenvalue_bound (α : ℝ) (ha : 1/2≤α) (n : ℕ) (i : Fin n) :
    |(R_hermitian α n).eigenvalues i|≤4 := by
  let h := R_hermitian α n
  let u : Fin n → ℝ := h.eigenvectorBasis i
  have hu : u≠0 := by
    intro H
    have HH := h.eigenvectorBasis.orthonormal.1 i
    have HH' : h.eigenvectorBasis i=0 := by
      apply PiLp.ext
      intro j
      exact congrFun H j
    rw [HH',norm_zero] at HH
    norm_num at HH
  have he : emb u≠0 := by
    intro H
    apply hu
    apply emb_injective
    rw [H]
    simp [emb]
  have E : finiteOp α n (emb u)=h.eigenvalues i • emb u := by
    have H := h.mulVec_eigenvectorBasis i
    change R n α *ᵥ u = h.eigenvalues i • u at H
    rw [finiteOp_emb,← emb_smul,H]
  have H := (finiteOp α n).le_opNorm (emb u)
  rw [E,norm_smul,Real.norm_eq_abs] at H
  exact le_of_mul_le_mul_right (H.trans (mul_le_mul_of_nonneg_right (finiteOp_norm_bound α ha n) (norm_nonneg _))) (norm_pos_iff.mpr he)

theorem R_logdet (α : ℝ) (ha : 1/2≤α) (n : ℕ) (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) :
    HasSum (fun m : ℕ => logCoeff r m * (R n α^(m+1)).trace)
      (Real.log ((1-r • R n α).det)) := by
  apply logdet_hermitian _ (R_hermitian α n)
  intro i
  rw [abs_mul,abs_of_nonneg hr]
  exact (mul_le_mul_of_nonneg_left (R_eigenvalue_bound α ha n i) hr).trans_lt hr4


/-- Exact finite trace of the logarithmic nuclear representation. -/
theorem finiteLog_trace (α : ℝ) (ha : 1/2≤α) (n : ℕ) (r : ℝ)
    (hr : 0≤r) (hr4 : r*4<1) :
    (((diffSeries α ha).truncate n).logDifference
      (finiteOp α n) (finiteOp (1/2) n) 4 (by norm_num)
      (finiteOp_norm_bound α ha n) (finiteOp_norm_bound (1/2) (by norm_num) n) r hr hr4).trace =
      Real.log ((1-r • R n α).det)-Real.log ((1-r • R n (1/2)).det) := by
  rw [logDifference,combine_trace]
  simp_rw [logPiece,scale_trace,finite_power_trace,mul_sub]
  exact ((R_logdet α ha n r hr hr4).sub (R_logdet (1/2) (by norm_num) n r hr hr4)).tsum_eq

/-- The logarithmic shift is the limit of the exact q_n characteristic
determinant ratio, before using any asymptotics of the special functions. -/
theorem q_log_trace_limit (α : ℝ) (ha : 1/2≤α) (r : ℝ) (hr : 0≤r) (hr4 : r*4<1) :
    Tendsto (fun n => Real.log (DualHahnCore.q α (r-1/4) n) -
      Real.log (DualHahnCore.q (1/2) (r-1/4) n)) atTop
      (𝓝 (((diffSeries α ha).logDifference (greenOp α ha) (greenOp (1/2) (by norm_num))
        4 (by norm_num) (green_norm_bound α ha) (green_norm_bound (1/2) (by norm_num))
        r hr hr4).trace)) := by
  have E (a : ℝ) (ha' : 0<a) (n : ℕ) :
      (1-r • R n a).det=DualHahnCore.q a (r-1/4) n := by
    have H := HilbertFiniteCharacteristic.green_characteristic a (r-1/4) ha' n
    rw [show r-1/4+1/4=r by ring] at H
    exact H
  have H := green_log_trace_limit α ha r hr hr4
  simp_rw [finiteLog_trace,E α (by linarith : 0<α),E (1/2) (by norm_num : 0<(1/2:ℝ))] at H
  exact H

#print axioms finiteLog_trace
#print axioms q_log_trace_limit
#print axioms R_eigenvalue_bound
#print axioms R_logdet
end GreenLogDet
