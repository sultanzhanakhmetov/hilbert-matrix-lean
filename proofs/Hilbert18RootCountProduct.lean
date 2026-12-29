import Hilbert18CosineUniform
import Hilbert18RootProductBound
import Hilbert18SelectedRatio
open Finset Set
open scoped Topology BigOperators
namespace Hilbert18RootCountProduct
open Hilbert18RootProductBound Hilbert18SinhProduct Hilbert18SortedSpectrum Hilbert18RelativeThreshold Hilbert18RootUniqueness HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1500000

noncomputable def U (α:ℝ) (n:ℕ) (a:ℝ):ℝ:=Hilbert18CosineUniform.scale α a*(anchor α n)^(-exponent a)*detHilbert n α (Real.cosh (Real.pi*a))
noncomputable def freqAt (α:ℝ) (n:ℕ) (i:Fin (Fintype.card (Fin n))):ℝ:=Hilbert18Statement.freq (Hilbert18Statement.lambda n α i)

theorem det_one_pos (α:ℝ) (n:ℕ) (hα:1/2≤α):0<detHilbert n α 1 := by
  rw [sorted_det_product]
  apply Finset.prod_pos
  intro i _
  have H:=sorted_bounds n α hα i
  apply sub_pos.mpr
  rw [one_div,mul_comm,← div_eq_mul_inv]
  exact (div_lt_one Real.pi_pos).mpr H.2

theorem freqAt_pos (α:ℝ) (n:ℕ) (hα:1/2≤α) (i:Fin (Fintype.card (Fin n))):0<freqAt α n i:=
  freq_pos _ (sorted_bounds n α hα i).1 (sorted_bounds n α hα i).2

theorem U_product (α:ℝ) (n:ℕ) (hα:1/2≤α) (hN:0<anchor α n):
    U α n=(fun a=>((anchor α n)^(3/8:ℝ)*detHilbert n α 1)*scale α a*
      Real.exp (-Real.log (anchor α n)*a^2/2)*∏ i:Fin (Fintype.card (Fin n)),sinhRatio (freqAt α n i) a) := by
  funext a
  unfold U freqAt scale Hilbert18CosineUniform.scale
  rw [sinh_det_product n α a hα]
  have E:(anchor α n)^(-exponent a)=(anchor α n)^(3/8:ℝ)*Real.exp (-Real.log (anchor α n)*a^2/2):=by
    rw [show -exponent a=3/8+(-a^2/2) by unfold exponent;ring,Real.rpow_add hN,Real.rpow_def_of_pos hN (-a^2/2)]
    congr 2;ring
  rw [E];ring

theorem U_mid_lower (α:ℝ) (n:ℕ) (hα:1/2≤α) (hN:1≤anchor α n)
    (x d:ℝ) (hx:0<x-d) (hd:0≤d)
    (hzero:∀ i:Fin (Fintype.card (Fin n)),freqAt α n i<x-d ∨ x+d<freqAt α n i):
    mid (scale α) x d*(∏ i:Fin (Fintype.card (Fin n)),mid (sinhRatio (freqAt α n i)) x d)≤mid (U α n) x d := by
  rw [U_product α n hα (by linarith:0<anchor α n),mid_mul,mid_mul,mid_mul,mid_const _ _ _ (mul_ne_zero (Real.rpow_pos_of_pos (by linarith:0<anchor α n) _).ne' (det_one_pos α n hα).ne'),one_mul,mid_prod]
  have HS:=scale_mid_ge α x d hx hd
  have HE:=exp_mid_ge (Real.log (anchor α n)) x d (Real.log_nonneg hN)
  have HP:1≤∏ i:Fin (Fintype.card (Fin n)),mid (sinhRatio (freqAt α n i)) x d:=by
    have H := Finset.prod_le_prod (s:=univ) (f:=fun _=>(1:ℝ)) (g:=fun i=>mid (sinhRatio (freqAt α n i)) x d) (by intros;norm_num)
      (fun i _=>(ratio_selected _ x d (freqAt_pos α n hα i) hx hd (hzero i)).1)
    simpa using H
  have HB:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left HE (by linarith : 0≤mid (scale α) x d)) (by linarith:0≤∏ i:Fin (Fintype.card (Fin n)),mid (sinhRatio (freqAt α n i)) x d)
  simpa using HB

theorem no_two_selected (α:ℝ) (n:ℕ) (hα:1/2≤α) (hN:1≤anchor α n)
    (x d:ℝ) (hx:0<x-d) (hd:0≤d)
    (hzero:∀ i:Fin (Fintype.card (Fin n)),freqAt α n i<x-d ∨ x+d<freqAt α n i)
    (hupper:mid (U α n) x d≤8/5):
    (univ.filter (fun i:Fin (Fintype.card (Fin n))=>13/10≤mid (minus (freqAt α n i)) x d)).card≤1 := by
  classical
  let r:=fun i:Fin (Fintype.card (Fin n))=>mid (sinhRatio (freqAt α n i)) x d
  have Hr(i:Fin (Fintype.card (Fin n))):1≤r i:=(ratio_selected _ x d (freqAt_pos α n hα i) hx hd (hzero i)).1
  have HP:1≤∏ i,r i:=by
    simpa using Finset.prod_le_prod (s:=univ) (f:=fun _=>(1:ℝ)) (g:=r) (by intros;norm_num) (fun i _=>Hr i)
  have Hlower:=U_mid_lower α n hα hN x d hx hd hzero
  have HS:=scale_mid_ge α x d hx hd
  have Hfirst:(∏ i,r i)≤mid (scale α) x d*(∏ i,r i):=by simpa using mul_le_mul_of_nonneg_right HS (by linarith:0≤∏ i,r i)
  have Hprod:(∏ i,r i)≤8/5:=Hfirst.trans (Hlower.trans hupper)
  refine (Finset.card_le_card (s:=(univ.filter fun i=>13/10≤mid (minus (freqAt α n i)) x d)) (t:=univ.filter fun i=>13/10≤r i) ?_).trans (at_most_one univ r (fun i _=>Hr i) Hprod)
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans (ratio_selected _ x d (freqAt_pos α n hα i) hx hd (hzero i)).2⟩

theorem no_selected_artificial (α:ℝ) (n:ℕ) (hα:1/2<α) (hN:1≤anchor α n)
    (d:ℝ) (hd:0<d)
    (hzero:∀ i:Fin (Fintype.card (Fin n)),freqAt α n i<2*d-d ∨ 2*d+d<freqAt α n i)
    (hupper:mid (U α n) (2*d) d≤8/5)
    (i:Fin (Fintype.card (Fin n))) :
    mid (minus (freqAt α n i)) (2*d) d<13/10 := by
  let r:=fun j:Fin (Fintype.card (Fin n))=>mid (sinhRatio (freqAt α n j)) (2*d) d
  have hx:0<2*d-d:=by linarith
  have Hr(j:Fin (Fintype.card (Fin n))):1≤r j:=(ratio_selected _ _ _ (freqAt_pos α n hα.le j) hx hd.le (hzero j)).1
  have Hlower:=U_mid_lower α n hα.le hN _ _ hx hd.le hzero
  have HS:mid (scale α) (2*d) d=4/3:=by
    unfold scale mid
    simp only [if_neg hα.ne']
    rw [abs_of_pos (mul_pos (by linarith) (by linarith))]
    field_simp [hd.ne']
    <;> ring
  have Hp:r i≤∏ j,r j:=by
    classical
    have Hrest:1≤∏ j∈univ.erase i,r j:=by
      simpa using Finset.prod_le_prod (s:=univ.erase i) (f:=fun _=>(1:ℝ)) (g:=r) (by intros;norm_num) (fun j _=>Hr j)
    have He:=Finset.prod_erase_mul (s:=univ) (f:=r) (mem_univ i)
    rw [← He]
    simpa using mul_le_mul_of_nonneg_right Hrest (by linarith [Hr i])
  rw [HS] at Hlower
  have Hm:mid (minus (freqAt α n i)) (2*d) d≤r i:=(ratio_selected _ _ _ (freqAt_pos α n hα.le i) hx hd.le (hzero i)).2
  nlinarith [Hp,Hm,Hlower,hupper]

#print axioms no_selected_artificial
#print axioms det_one_pos
#print axioms freqAt_pos
#print axioms U_product
#print axioms U_mid_lower
#print axioms no_two_selected
end Hilbert18RootCountProduct
