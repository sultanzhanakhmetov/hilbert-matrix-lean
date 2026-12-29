import ComplexSeriesUniqueness

open Filter Finset
open scoped Topology
namespace DoubleSeriesShift
set_option maxHeartbeats 1000000
abbrev Array := ℕ×ℕ → ℂ

noncomputable def Eval (A : Array) (r s : ℝ) : ℂ :=
  ∑' mn : ℕ×ℕ, A mn*(r:ℂ)^mn.1*(s:ℂ)^mn.2

def shiftX (A : Array) : Array
  | (0,_) => 0
  | (m+1,n) => A (m,n)

def swap (A : Array) : Array := fun mn => A (mn.2,mn.1)

def shiftY (A : Array) : Array := swap (shiftX (swap A))

theorem weighted_norm (A : Array) (hA : Summable (fun mn => ‖A mn‖))
    (r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) :
    Summable (fun mn : ℕ×ℕ => ‖A mn*(r:ℂ)^mn.1*(s:ℂ)^mn.2‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hA
  intro mn
  rw [norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (by positivity : 0≤‖A mn‖*|r|^mn.1) (pow_le_one₀ (abs_nonneg _) hs)).trans
    (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (abs_nonneg _) hr))

theorem shiftX_norm (A : Array) (hA : Summable (fun mn => ‖A mn‖)) :
    Summable (fun mn => ‖shiftX A mn‖) := by
  apply (summable_prod_of_nonneg (fun mn => norm_nonneg (shiftX A mn))).mpr
  constructor
  · intro m
    cases m with
    | zero => simp only [shiftX,norm_zero]; exact summable_zero
    | succ m => exact hA.prod_factor m
  · rw [← summable_nat_add_iff 1]
    exact hA.prod

theorem swap_norm (A : Array) (hA : Summable (fun mn => ‖A mn‖)) :
    Summable (fun mn => ‖swap A mn‖) := hA.prod_symm

theorem shiftY_norm (A : Array) (hA : Summable (fun mn => ‖A mn‖)) :
    Summable (fun mn => ‖shiftY A mn‖) := swap_norm _ (shiftX_norm _ (swap_norm _ hA))

theorem eval_shiftX (A : Array) (hA : Summable (fun mn => ‖A mn‖)) (r s : ℝ)
    (hr : |r|≤1) (hs : |s|≤1) : Eval (shiftX A) r s=(r:ℂ)*Eval A r s := by
  have H := (weighted_norm _ (shiftX_norm A hA) r s hr hs).of_norm
  have HA := (weighted_norm _ hA r s hr hs).of_norm
  unfold Eval
  rw [H.tsum_prod,HA.tsum_prod]
  rw [H.prod.tsum_eq_zero_add]
  simp only [shiftX,zero_mul,tsum_zero,zero_add]
  have E (m n : ℕ) :
      A (m,n)*(r:ℂ)^(m+1)*(s:ℂ)^n =
        (r:ℂ)*(A (m,n)*(r:ℂ)^m*(s:ℂ)^n) := by rw [pow_succ]; ring
  simp_rw [E,tsum_mul_left]

theorem eval_swap (A : Array) (r s : ℝ) : Eval (swap A) r s=Eval A s r := by
  unfold Eval
  rw [← (Equiv.prodComm ℕ ℕ).tsum_eq (fun mn : ℕ×ℕ => A mn*(s:ℂ)^mn.1*(r:ℂ)^mn.2)]
  apply tsum_congr
  intro mn
  simp only [swap,Equiv.prodComm_apply,Prod.swap]
  ring

theorem eval_shiftY (A : Array) (hA : Summable (fun mn => ‖A mn‖)) (r s : ℝ)
    (hr : |r|≤1) (hs : |s|≤1) : Eval (shiftY A) r s=(s:ℂ)*Eval A r s := by
  rw [shiftY,eval_swap,eval_shiftX _ (swap_norm _ hA) s r hs hr,eval_swap]

theorem norm_add (A B : Array) (hA : Summable (fun mn => ‖A mn‖)) (hB : Summable (fun mn => ‖B mn‖)) :
    Summable (fun mn => ‖A mn+B mn‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun mn => norm_add_le _ _) (hA.add hB)

theorem norm_sub (A B : Array) (hA : Summable (fun mn => ‖A mn‖)) (hB : Summable (fun mn => ‖B mn‖)) :
    Summable (fun mn => ‖A mn-B mn‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun mn => norm_sub_le _ _) (hA.add hB)

theorem norm_scale (A : Array) (hA : Summable (fun mn => ‖A mn‖)) (c : ℂ) :
    Summable (fun mn => ‖c*A mn‖) := by simp_rw [norm_mul]; exact hA.mul_left _

theorem eval_add (A B : Array) (hA : Summable (fun mn => ‖A mn‖)) (hB : Summable (fun mn => ‖B mn‖))
    (r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) : Eval (fun mn => A mn+B mn) r s=Eval A r s+Eval B r s := by
  unfold Eval
  simp_rw [add_mul]
  exact ((weighted_norm A hA r s hr hs).of_norm).tsum_add ((weighted_norm B hB r s hr hs).of_norm)

theorem eval_sub (A B : Array) (hA : Summable (fun mn => ‖A mn‖)) (hB : Summable (fun mn => ‖B mn‖))
    (r s : ℝ) (hr : |r|≤1) (hs : |s|≤1) : Eval (fun mn => A mn-B mn) r s=Eval A r s-Eval B r s := by
  unfold Eval
  simp_rw [sub_mul]
  exact ((weighted_norm A hA r s hr hs).of_norm).tsum_sub ((weighted_norm B hB r s hr hs).of_norm)

theorem eval_scale (A : Array) (c : ℂ) (r s : ℝ) :
    Eval (fun mn => c*A mn) r s=c*Eval A r s := by
  unfold Eval
  simp_rw [mul_assoc,tsum_mul_left]

noncomputable def origin : Array := fun mn => if mn=(0,0) then 1 else 0

theorem origin_norm : Summable (fun mn => ‖origin mn‖) := by
  apply summable_of_ne_finset_zero (s:={(0,0)})
  intro mn hmn
  simp [origin,show mn≠(0,0) from by simpa using hmn]

theorem eval_origin (r s : ℝ) : Eval origin r s=1 := by
  unfold Eval origin
  rw [tsum_eq_sum (s:={(0,0)})]
  · simp
  · intro mn hmn
    simp [show mn≠(0,0) from by simpa using hmn]

#print axioms shiftX_norm
#print axioms eval_shiftX
#print axioms eval_shiftY
#print axioms eval_add
#print axioms eval_sub
#print axioms eval_scale
#print axioms eval_origin
end DoubleSeriesShift
