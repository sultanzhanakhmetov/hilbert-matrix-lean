import HilbertWaveSmooth
import HilbertAnalytic

open Filter Set
open scoped Topology
namespace HilbertMixedResidual
open HilbertWaveFrequency HilbertWaveMixed HilbertWaveSmooth HilbertTransfer HilbertAnalytic
set_option maxHeartbeats 1500000

noncomputable def M (b a X : ℝ) := (11+|a|)^4*(2+|Real.log (X/b)|)^6

theorem log_shift_bound (b X y : ℝ) (hb : 0<b) (hX : 2≤X)
    (hy : y ∈ Icc (X-1) (X+1)) :
    |Real.log (y/b)|≤|Real.log (X/b)|+1 := by
  have hXp : 0<X := by linarith
  have hyp : 0<y := by linarith [hy.1]
  have h1 : y/X≤2 := (div_le_iff₀ hXp).2 (by linarith [hy.2])
  have h2 : X/y≤2 := (div_le_iff₀ hyp).2 (by linarith [hy.1])
  have H1 := Real.log_le_sub_one_of_pos (div_pos hyp hXp)
  have H2 := Real.log_le_sub_one_of_pos (div_pos hXp hyp)
  have E : Real.log (X/y)= -Real.log (y/X) := by
    rw [Real.log_div hXp.ne' hyp.ne',Real.log_div hyp.ne' hXp.ne']; ring
  rw [E] at H2
  have Habs : |Real.log (y/X)|≤1 := abs_le.mpr ⟨by linarith,by linarith⟩
  have E' : Real.log (y/b)=Real.log (y/X)+Real.log (X/b) := by
    rw [Real.log_div hyp.ne' hb.ne',Real.log_div hyp.ne' hXp.ne',Real.log_div hXp.ne' hb.ne']; ring
  rw [E']
  exact (abs_add_le _ _).trans (by linarith)

theorem local_mixed_bound (b a X y : ℝ) (hb : 0<b) (hX : 2≤X)
    (hy : y ∈ Icc (X-1) (X+1)) (p l : ℕ) (hp : p≤4) (hl : l≤6) :
    ‖mixed b a p l y‖≤M b a X * y^(-1/2-(p:ℝ)) := by
  have hyp : 0<y := by linarith [hy.1]
  have hpl : (p:ℝ)+l+1+|a|≤11+|a| := by
    have H1 : (p:ℝ)≤4 := by exact_mod_cast hp
    have H2 : (l:ℝ)≤6 := by exact_mod_cast hl
    linarith
  have Hg : ((p:ℝ)+l+1+|a|)^p≤(11+|a|)^4 :=
    (pow_le_pow_left₀ (by positivity) hpl p).trans (pow_le_pow_right₀ (by linarith [abs_nonneg a]) hp)
  have Hlog := log_shift_bound b X y hb hX hy
  have Hh : (1+|Real.log (y/b)|)^l≤(2+|Real.log (X/b)|)^6 :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1+|Real.log (y/b)|≤2+|Real.log (X/b)|) l).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg (Real.log (X/b))]) hl)
  calc
    _ ≤ y^(-1/2-(p:ℝ))*((p:ℝ)+l+1+|a|)^p*(1+|Real.log (y/b)|)^l := mixed_norm_bound b a p l y hyp
    _ ≤ y^(-1/2-(p:ℝ))*(11+|a|)^4*(2+|Real.log (X/b)|)^6 := by
      gcongr
    _ = _ := by unfold M; ring

noncomputable def compareDefect (b a σ X : ℝ) (l : ℕ) : ℂ :=
  let dp : ℝ := (X+1/2)^2-σ^2
  let dm : ℝ := (X-1/2)^2-σ^2
  (dp:ℂ)*(mixed b a 0 l X-mixed b a 0 l (X+1))+
  (dm:ℂ)*(mixed b a 0 l X-mixed b a 0 l (X-1))+
  (X^2:ℝ)*mixed b a 2 l X+(2*X:ℝ)*mixed b a 1 l X

theorem compareDefect_hasDeriv (b a σ X : ℝ) (l : ℕ) :
    HasDerivAt (fun z => compareDefect b z σ X l) (compareDefect b a σ X (l+1)) a := by
  unfold compareDefect
  dsimp
  exact ((((mixed_frequency b a 0 l X).sub (mixed_frequency b a 0 l (X+1))).const_mul _).add
    (((mixed_frequency b a 0 l X).sub (mixed_frequency b a 0 l (X-1))).const_mul _)).add
    ((mixed_frequency b a 2 l X).const_mul _) |>.add ((mixed_frequency b a 1 l X).const_mul _)

theorem compareDefect_iterated (b a σ X : ℝ) (l : ℕ) :
    iteratedDeriv l (fun z => compareDefect b z σ X 0) a=compareDefect b a σ X l := by
  induction l generalizing a with
  | zero => simp
  | succ l ih =>
    rw [iteratedDeriv_succ]
    rw [show iteratedDeriv l (fun z => compareDefect b z σ X 0)=(fun z => compareDefect b z σ X l) from funext ih]
    exact (compareDefect_hasDeriv b a σ X l).deriv

theorem compareDefect_bound_raw (b a σ X : ℝ) (hb : 0<b) (hX : 2≤X)
    (hσ : |σ|≤X-1) (l : ℕ) (hl : l≤6) :
    ‖compareDefect b a σ X l‖≤
      (1/4+σ^2)*(M b a X*X^(-5/2:ℝ))+
      (X/3)*(M b a X*X^(-7/2:ℝ))+
      X^2*(M b a X*(X-1)^(-9/2:ℝ)) := by
  have hXp : 0<X := by linarith
  let f := mixed b a 0 l
  let u := f X
  let up := f (X+1)
  let um := f (X-1)
  let d1 := mixed b a 1 l X
  let d2 := mixed b a 2 l X
  let d3 := mixed b a 3 l X
  let ep := up-(u+d1+d2/2+d3/6)
  let em := um-(u-d1+d2/2-d3/6)
  have h1 : up=u+d1+d2/2+d3/6+ep := by dsimp [ep]; ring
  have h2 : um=u-d1+d2/2-d3/6+em := by dsimp [em]; ring
  have hc (y : ℝ) (hy : y∈Icc (X-1) (X+1)) : ContDiffAt ℝ 4 f y :=
    mixed_contDiffAt b a 0 l y (by linarith [hy.1]) hb 4
  have hM : 0≤M b a X := by unfold M; positivity
  have hC (y : ℝ) (hy : y∈Icc (X-1) (X+1)) :
      ‖iteratedDeriv 4 f y‖≤M b a X*(X-1)^(-9/2:ℝ) := by
    have hyp : 0<y := by linarith [hy.1]
    rw [mixed_spatial_iterated b a l 4 y hyp hb]
    have HH := local_mixed_bound b a X y hb hX hy 4 l (by norm_num) hl
    norm_num at HH
    have Hpow : y^(-(9/2):ℝ)≤(X-1)^(-(9/2):ℝ) := Real.rpow_le_rpow_of_nonpos (by linarith) hy.1 (by norm_num)
    have H := HH.trans (mul_le_mul_of_nonneg_left Hpow hM)
    convert H using 1 <;> norm_num
  have Hp := taylor_cubic_forward f X (M b a X*(X-1)^(-9/2:ℝ))
    (fun t ht => hc t ⟨by linarith [ht.1],ht.2⟩)
    (fun t ht => hC t ⟨by linarith [ht.1],ht.2⟩)
  have Hm := taylor_cubic_backward f X (M b a X*(X-1)^(-9/2:ℝ))
    (fun t ht => hc t ⟨ht.1,by linarith [ht.2]⟩)
    (fun t ht => hC t ⟨ht.1,by linarith [ht.2]⟩)
  have E1 : iteratedDeriv 1 f X=d1 := mixed_spatial_iterated b a l 1 X hXp hb
  have E2 : iteratedDeriv 2 f X=d2 := mixed_spatial_iterated b a l 2 X hXp hb
  have E3 : iteratedDeriv 3 f X=d3 := mixed_spatial_iterated b a l 3 X hXp hb
  rw [E1,E2,E3] at Hp Hm
  have Hd2 : ‖d2‖≤M b a X*X^(-5/2:ℝ) := by
    have H := local_mixed_bound b a X X hb hX ⟨by linarith,by linarith⟩ 2 l (by norm_num) hl
    norm_num at H
    convert H using 1 <;> norm_num [d2]
  have Hd3 : ‖d3‖≤M b a X*X^(-7/2:ℝ) := by
    have H := local_mixed_bound b a X X hb hX ⟨by linarith,by linarith⟩ 3 l (by norm_num) hl
    norm_num at H
    convert H using 1 <;> norm_num [d3]
  have HR := centered_residual_bound X σ (by linarith) hσ u up um d1 d2 d3 ep em h1 h2
  have Hp' : ‖ep‖≤M b a X*(X-1)^(-9/2:ℝ)/6 := Hp
  have Hm' : ‖em‖≤M b a X*(X-1)^(-9/2:ℝ)/6 := Hm
  calc
    _ ≤ (1/4+σ^2)*‖d2‖+(X/3)*‖d3‖+3*X^2*(‖ep‖+‖em‖) := HR
    _ ≤ _ := by
      have HH1 := mul_le_mul_of_nonneg_left Hd2 (show 0≤1/4+σ^2 by positivity)
      have HH2 := mul_le_mul_of_nonneg_left Hd3 (show 0≤X/3 by positivity)
      have HH3 := mul_le_mul_of_nonneg_left (add_le_add Hp' Hm') (show 0≤3*X^2 by positivity)
      nlinarith [HH1,HH2,HH3]

#print axioms log_shift_bound
#print axioms local_mixed_bound
#print axioms compareDefect_iterated
#print axioms compareDefect_bound_raw
end HilbertMixedResidual
