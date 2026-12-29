import HilbertContinuationLog
open Complex Set
namespace Hilbert18BarnesStrip
open HilbertContinuationLog
set_option maxHeartbeats 1000000

theorem sin_gt_x_cos (x:ℝ)(hx:0<x)(hxπ:x<Real.pi):x*Real.cos x<Real.sin x:=by
  let f:=fun t:ℝ=>Real.sin t-t*Real.cos t
  have hd(t:ℝ):HasDerivAt f (t*Real.sin t) t:=by
    unfold f
    convert (Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)) using 1 <;> simp [id] <;> ring
  have H:StrictMonoOn f (Icc 0 Real.pi):=strictMonoOn_of_deriv_pos (convex_Icc _ _) (by dsimp [f];fun_prop) (by
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t).deriv]
    exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2))
  have HH:=H (show 0∈Icc (0:ℝ) Real.pi from ⟨le_rfl,Real.pi_pos.le⟩) (show x∈Icc (0:ℝ) Real.pi from ⟨hx.le,hxπ.le⟩) hx
  simpa [f] using HH

theorem sinh_lt_x_cosh (x:ℝ)(hx:0<x):Real.sinh x<x*Real.cosh x:=by
  let f:=fun t:ℝ=>t*Real.cosh t-Real.sinh t
  have hd(t:ℝ):HasDerivAt f (t*Real.sinh t) t:=by
    unfold f
    convert ((hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)).sub (Real.hasDerivAt_sinh t) using 1 <;> simp [id] <;> ring
  have H:StrictMonoOn f (Ici 0):=strictMonoOn_of_deriv_pos (convex_Ici _) (by dsimp [f];fun_prop) (by
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd t).deriv]
    exact mul_pos ht (Real.sinh_pos_iff.mpr ht))
  have HH:=H (show 0∈Ici (0:ℝ) from by simp) (show x∈Ici (0:ℝ) from hx.le) hx
  simpa [f] using HH

theorem S_eq(d:ℂ)(hd:d≠0):S d=Complex.sin (((Real.pi/2:ℝ):ℂ)*d)/d:=by
  rw [S,dslope_of_ne _ hd,slope_def_field,sub_zero]
  simp [sn]

theorem S_neg(d:ℂ):S (-d)=S d:=by
  by_cases h:d=0
  · simp [h]
  rw [S_eq _ (neg_ne_zero.mpr h),S_eq _ h,mul_neg,Complex.sin_neg,neg_div_neg_eq]

theorem S_conj(d:ℂ):S (starRingEnd ℂ d)=starRingEnd ℂ (S d):=by
  by_cases h:d=0
  · simp [h,S_zero,← Complex.ofReal_div]
  rw [S_eq _ ((map_ne_zero _).mpr h),S_eq _ h,map_div₀]
  rw [← Complex.sin_conj,map_mul]
  simp [← Complex.ofReal_div]

theorem components(d:ℂ)(hd:d≠0):
    (S d).re=(Real.sin (Real.pi/2*d.re)*Real.cosh (Real.pi/2*d.im)*d.re+
      Real.cos (Real.pi/2*d.re)*Real.sinh (Real.pi/2*d.im)*d.im)/normSq d ∧
    (S d).im=(Real.cos (Real.pi/2*d.re)*Real.sinh (Real.pi/2*d.im)*d.re-
      Real.sin (Real.pi/2*d.re)*Real.cosh (Real.pi/2*d.im)*d.im)/normSq d:=by
  have Er:(((Real.pi/2:ℝ):ℂ)*d).re=Real.pi/2*d.re:=by simp [Complex.mul_re]
  have Ei:(((Real.pi/2:ℝ):ℂ)*d).im=Real.pi/2*d.im:=by simp [Complex.mul_im]
  rw [S_eq _ hd,Complex.sin_eq,Er,Ei,← Complex.ofReal_sin,← Complex.ofReal_cosh,← Complex.ofReal_cos,← Complex.ofReal_sinh]
  constructor <;> simp only [Complex.div_re,Complex.div_im,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one,sub_neg_eq_add] <;> ring

theorem S_slit_quadrant(d:ℂ)(hr:0≤d.re)(hr2:d.re<2)(hi:0≤d.im):S d∈slitPlane:=by
  by_cases h:d=0
  · rw [h,S_zero]
    exact mem_slitPlane_iff.mpr (Or.inl (by simp;positivity))
  obtain ⟨HR,HI⟩:=components d h
  have hn:0<normSq d:=normSq_pos.mpr h
  have hk:0<Real.pi/2:=by positivity
  have hx:Real.pi/2*d.re<Real.pi:=by nlinarith
  by_cases hre:d.re=0
  · have hip:0<d.im:=lt_of_le_of_ne hi (by intro e;apply h;apply Complex.ext <;> simp [hre,← e])
    apply mem_slitPlane_iff.mpr
    left
    simp only [HR,hre,mul_zero,Real.sin_zero,Real.cos_zero,zero_mul,one_mul,zero_add]
    exact div_pos (mul_pos (Real.sinh_pos_iff.mpr (mul_pos hk hip)) hip) hn
  have hrp:0<d.re:=lt_of_le_of_ne hr (Ne.symm hre)
  have hs:0<Real.sin (Real.pi/2*d.re):=Real.sin_pos_of_pos_of_lt_pi (mul_pos hk hrp) hx
  by_cases him:d.im=0
  · apply mem_slitPlane_iff.mpr
    left
    rw [HR,him,mul_zero,Real.cosh_zero,mul_one,mul_zero,add_zero]
    exact div_pos (mul_pos hs hrp) hn
  have hip:0<d.im:=lt_of_le_of_ne hi (Ne.symm him)
  have hsh:0<Real.sinh (Real.pi/2*d.im):=Real.sinh_pos_iff.mpr (mul_pos hk hip)
  have hch:=Real.cosh_pos (Real.pi/2*d.im)
  apply mem_slitPlane_iff.mpr
  right
  apply ne_of_lt
  rw [HI]
  apply div_neg_of_neg_of_pos _ hn
  by_cases hc:Real.cos (Real.pi/2*d.re)≤0
  · exact sub_neg_of_lt ((mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc hsh.le) hr).trans_lt (mul_pos (mul_pos hs hch) hip))
  have hc':0<Real.cos (Real.pi/2*d.re):=lt_of_not_ge hc
  have Hs:=sin_gt_x_cos _ (mul_pos hk hrp) hx
  have Hh:=sinh_lt_x_cosh _ (mul_pos hk hip)
  have A:=mul_lt_mul_of_pos_right Hh (mul_pos hc' hrp)
  have B:=mul_lt_mul_of_pos_right Hs (mul_pos hch hip)
  nlinarith only [A,B]

theorem S_slit(d:ℂ)(hl:-2<d.re)(hu:d.re<2):S d∈slitPlane:=by
  have conj_slit(z:ℂ):starRingEnd ℂ z∈slitPlane ↔ z∈slitPlane:=by rw [mem_slitPlane_iff,mem_slitPlane_iff];simp
  by_cases hr:0≤d.re
  · by_cases hi:0≤d.im
    · exact S_slit_quadrant d hr hu hi
    · have H:=S_slit_quadrant (starRingEnd ℂ d) (by simpa) (by simpa) (by simp;linarith)
      rw [S_conj,conj_slit] at H
      exact H
  · have Hre:0≤(-d).re:=by simp;linarith
    have Hre2:(-d).re<2:=by simp;linarith
    by_cases hi:0≤(-d).im
    · simpa only [S_neg] using S_slit_quadrant (-d) Hre Hre2 hi
    · have H:=S_slit_quadrant (starRingEnd ℂ (-d)) (by simpa only [Complex.conj_re] using Hre) (by simpa only [Complex.conj_re] using Hre2) (by simp;simpa using (le_of_not_ge hi))
      rw [S_conj,conj_slit,S_neg] at H
      exact H

#print axioms sin_gt_x_cos
#print axioms sinh_lt_x_cosh
#print axioms S_eq
#print axioms S_neg
#print axioms S_conj
#print axioms components
#print axioms S_slit_quadrant
#print axioms S_slit
end Hilbert18BarnesStrip
