import Hilbert18AwayJets
open Set
namespace Hilbert18NearJets
open Hilbert18JetAlgebra Hilbert18JetAdd Hilbert18JetCompose Hilbert18JetTransfer
open Hilbert18AwayJets Hilbert18UniformFlat HilbertWFlat ReferenceFlatTail
open Hilbert18UniformCoercivity HilbertReciprocalCoercivity ReferenceSymbolAnalytic

theorem W_near_UB (A r : ℝ) (hA : 0≤A) (hr : 0<r) (hr1 : r<1)
    (hd : ∀ a∈Icc 0 A, ∀ u∈Icc 0 r, (1/2:ℝ)≤denom a u) :
    UB (Icc 0 A) (Icc 0 r) Wspec := by
  let P:=Icc 0 A
  let s:=Icc (0:ℝ) r
  have hs : UniqueDiffOn ℝ s := uniqueDiffOn_Icc hr
  have HE : UB P s (fun _=>E) := UB.of_fixed hs isCompact_Icc
    (fun x hx n=>(E_Cn n).contDiffAt (Iio_mem_nhds (hx.2.trans_lt hr1)))
  have Hb : UB P s (fun a _=>2*beta a) := by
    apply UB_const_parameter (2*beta A) (by unfold beta;positivity)
    intro a ha
    rw [abs_of_nonneg (show 0≤2*beta a by unfold beta;positivity)]
    exact mul_le_mul_of_nonneg_left (beta_bound A a hA ha) (by norm_num)
  have H1 : UB P s (fun _ _=>1) := UB_const_parameter 1 zero_le_one (by simp)
  have HP := Hb.mul hs HE
  have Hden : UB P s denom := by
    unfold denom
    simpa only [pow_two] using UB_sub (UB_add H1 (HE.mul hs HE)) HP
  have Hinv := UB_inv hs Hden (by norm_num : (0:ℝ)<1/2) hd
  have Hnum := (UB_sub H1 (CU_UB A 0 r hA hr)).mul hs HP
  have HW : UB P s flatW := by
    unfold flatW
    simpa only [div_eq_mul_inv] using Hnum.mul hs Hinv
  apply UB_congr hs HW
  · intro a ha x hx n
    have hx': x∈Icc (0:ℝ) 4 := ⟨hx.1,by linarith [hx.2]⟩
    rcases eq_or_lt_of_le ha.1 with h|h
    · rw [← h];exact HilbertCriticalWFlat.Wspec_smoothAt_crit n x hx'
    · exact Wspec_smoothAt a h n x hx'
  · intro a ha x hx
    exact flat_eq_nonnegative a x ha.1 (hx.2.trans_lt hr1) ((by norm_num : (0:ℝ)<1/2).trans_le (hd a ha x hx))

theorem W_UB (A : ℝ) (hA : 0≤A) : UB (Icc 0 A) (Icc 0 4) Wspec := by
  obtain ⟨r,hr,hr1,hd⟩:=uniform_denom_near A hA
  let t:=r/2
  have ht : 0<t := by dsimp [t];positivity
  have ht1 : t<1 := by dsimp [t];linarith
  have H := UB_union (W_near_UB A t hA ht ht1
    (fun a ha u hu=>hd a ha u (hu.2.trans_lt (show t<r by dsimp [t];linarith))))
    (W_away_UB A t hA ht (by linarith))
  have E : Icc (0:ℝ) t ∪ Icc t 4 = Icc 0 4 := Icc_union_Icc_eq_Icc ht.le (by linarith)
  rwa [E] at H

noncomputable def mExt (a x : ℝ) := 1-C0 a*x+Wspec a x
noncomputable def UExt (a x : ℝ) := -Real.log (mExt a x)

theorem mExt_eq (a x : ℝ) (hx : 0≤x) : mExt a x=m a x := (m_split a x hx).symm

theorem mExt_UB (A : ℝ) (hA : 0≤A) : UB (Icc 0 A) (Icc 0 4) mExt := by
  unfold mExt
  exact UB_add (UB_sub (UB_const_parameter 1 zero_le_one (by simp)) (CU_UB A 0 4 hA (by norm_num))) (W_UB A hA)

theorem UExt_eq (a x : ℝ) (hx : 0≤x) : UExt a x=U a x := by
  unfold UExt
  rw [mExt_eq a x hx,m,Real.log_exp,neg_neg]

theorem UExt_UB (A : ℝ) (hA : 0≤A) : UB (Icc 0 A) (Icc 0 4) UExt := by
  obtain ⟨c,hc,hc1,Hc⟩:=m_uniform_lower A hA
  exact UB_neg (UB_log (uniqueDiffOn_Icc (by norm_num)) (mExt_UB A hA) hc
    (fun a ha x hx=>by rw [mExt_eq a x hx.1];exact Hc a ha x hx))

#print axioms W_near_UB
#print axioms W_UB
#print axioms mExt_eq
#print axioms mExt_UB
#print axioms UExt_eq
#print axioms UExt_UB
end Hilbert18NearJets
