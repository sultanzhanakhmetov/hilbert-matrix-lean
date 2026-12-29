import HilbertPairAmplitude
open Filter Complex
open scoped Topology
namespace HilbertPairSquares
open HilbertStatement HilbertTheorem11Finish HilbertWaveFrequency
set_option maxHeartbeats 2000000

theorem approx_first (α β:ℝ) (hα:1/2≤α) (hβ:1<β):
    ∃ C≥0,∀ᶠ n:ℕ in atTop,
    |(n:ℝ)^(-exponent (frequency β))*detHilbert n α β -
      (complexAmplitude α (frequency β) β*phase (Real.log n) (frequency β)).re|≤C/(n:ℝ):=by
  let a:=frequency β
  let κ:=exponent a
  let σ:=(α-1)/2
  let A0:=A α a β
  obtain ⟨C,hC,H⟩:=HilbertUncenteredCorrection.correction α β hα hβ
  refine ⟨C+|σ| *A0*(|κ| +|a|),by dsimp [A0,A];positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with n hn hN
  dsimp only at hn
  let φ:=a*Real.log (n:ℝ)+theta α a β
  have hp:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hN':1≤(n:ℝ):=by exact_mod_cast hN
  rw [real_phase]
  change |(n:ℝ)^(-κ)*detHilbert n α β-A0*Real.cos φ|≤_
  change |(n:ℝ)^(-κ)*detHilbert n α β -
    (A0*Real.cos φ+σ*A0/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ))|≤C/(n:ℝ)^2 at hn
  have hb:|κ*Real.cos φ-a*Real.sin φ|≤|κ| +|a|:=by
    refine (abs_sub_le _ 0 _).trans ?_
    rw [sub_zero,zero_sub,abs_neg,abs_mul,abs_mul]
    nlinarith [mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg κ),
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one φ) (abs_nonneg a)]
  have hc:|σ*A0/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ)|≤ |σ| *A0/(n:ℝ)*(|κ| +|a|):=by
    rw [abs_mul,abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (show 0≤A0 from norm_nonneg _)]
    exact mul_le_mul_of_nonneg_left hb (by dsimp [A0,A];positivity)
  have hd:C/(n:ℝ)^2≤C/(n:ℝ):=by
    apply div_le_div_of_nonneg_left hC hp
    nlinarith
  calc
    _ ≤ |(n:ℝ)^(-κ)*detHilbert n α β -
       (A0*Real.cos φ+σ*A0/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ))|+
       |(A0*Real.cos φ+σ*A0/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ))-A0*Real.cos φ|:=abs_sub_le _ _ _
    _ ≤ C/(n:ℝ)+ |σ| *A0/(n:ℝ)*(|κ| +|a|):=by
      rw [add_sub_cancel_left]
      exact add_le_add (hn.trans hd) hc
    _ = _:=by ring

theorem square_bound (x u C M n:ℝ) (hn:1≤n) (hC:0≤C) (hM:|u|≤M)
    (h:|x-u| ≤C/n): |x^2-u^2|≤C*(2*M+C)/n:=by
  have hp:0<n:=by linarith
  have hCn:C/n≤C:=by
    apply (div_le_iff₀ hp).mpr
    nlinarith
  have H:|x+u|≤2*M+C:=by
    rw [show x+u=(x-u)+2*u by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
    linarith [h.trans hCn]
  rw [sq_sub_sq,abs_mul,mul_comm]
  calc
    _ ≤ (C/n)*(2*M+C):=mul_le_mul h H (abs_nonneg _) (by positivity)
    _ = _:=by ring

theorem pair_main (β:ℝ) (hβ:1<β):∃ C≥0,∀ᶠ n:ℕ in atTop,
    let a:=frequency β
    let κ:=exponent a
    |(n:ℝ)^(-2*κ)*(detHilbert n (1/2) β ^2+(β-1)*detHilbert n (3/2) β ^2)
      -A (1/2) a β ^2|≤C/(n:ℝ):=by
  let a:=frequency β
  let κ:=exponent a
  let z:=complexAmplitude (1/2) a β
  let w:=complexAmplitude (3/2) a β
  have hs:0<β-1:=by linarith
  have hw:w=z/((Real.sqrt (β-1):ℂ)*I):=by
    have H:=HilbertPairAmplitude.amplitude_shift a (frequency_pos hβ)
    dsimp only at H
    rwa [frequency_cosh hβ] at H
  obtain ⟨C,hC,HC⟩:=approx_first (1/2) β (by norm_num) hβ
  obtain ⟨D,hD,HD⟩:=approx_first (3/2) β (by norm_num) hβ
  refine ⟨C*(2*‖z‖+C)+(β-1)*D*(2*‖w‖+D),by positivity,?_⟩
  filter_upwards [HC,HD,eventually_ge_atTop (1:ℕ)] with n hn hm hN
  let p:=phase (Real.log n) a
  have hp:‖p‖=1:=by
    change ‖Complex.exp ((a:ℂ)*((Real.log (n:ℝ):ℝ):ℂ)*I)‖=1
    rw [Complex.norm_exp]
    have H:((a:ℂ)*((Real.log (n:ℝ):ℝ):ℂ)*I).re=0:=by simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im];ring
    rw [H,Real.exp_zero]
  let x:=(n:ℝ)^(-κ)*detHilbert n (1/2) β
  let y:=(n:ℝ)^(-κ)*detHilbert n (3/2) β
  let u:=(z*p).re
  let v:=(w*p).re
  have hu:|u|≤‖z‖:=by
    have H:=Complex.abs_re_le_norm (z*p)
    simpa [u,norm_mul,hp] using H
  have hv:|v|≤‖w‖:=by
    have H:=Complex.abs_re_le_norm (w*p)
    simpa [v,norm_mul,hp] using H
  have hN':1≤(n:ℝ):=by exact_mod_cast hN
  have hnp:0<(n:ℝ):=by linarith
  have h1:=square_bound x u C ‖z‖ n hN' hC hu hn
  have h2:=square_bound y v D ‖w‖ n hN' hD hv hm
  have Hshift:w*p=(z*p)*(-I)/(Real.sqrt (β-1):ℂ):=by
    rw [hw]
    field_simp [I_ne_zero,ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne']
    simp [I_sq]
    <;> ring
  have Hv: v=(z*p).im /Real.sqrt (β-1):=by
    change (w*p).re=(z*p).im/Real.sqrt (β-1)
    rw [Hshift,Complex.div_ofReal_re]
    simp [Complex.mul_re]
  have HE:u^2+(β-1)*v^2=‖z‖^2:=by
    rw [Hv,div_pow,Real.sq_sqrt hs.le]
    rw [show (β-1)*((z*p).im^2/(β-1))=(z*p).im^2 by field_simp [hs.ne']]
    rw [show u^2+(z*p).im^2=Complex.normSq (z*p) by simp [u,Complex.normSq_apply,pow_two]]
    rw [← Complex.sq_norm,norm_mul,hp,mul_one]
  change |(n:ℝ)^(-2*κ)*(detHilbert n (1/2) β ^2+(β-1)*detHilbert n (3/2) β ^2)-‖z‖^2|≤_
  have Hscale:(n:ℝ)^(-2*κ)=((n:ℝ)^(-κ))^2:=by
    rw [pow_two,← Real.rpow_add hnp];congr 1;ring
  rw [Hscale,show ((n:ℝ)^(-κ))^2*(detHilbert n (1/2) β ^2+(β-1)*detHilbert n (3/2) β ^2)=x^2+(β-1)*y^2 by dsimp [x,y];ring,← HE]
  rw [show x^2+(β-1)*y^2-(u^2+(β-1)*v^2)=(x^2-u^2)+(β-1)*(y^2-v^2) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_pos hs]
  exact (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hs.le)).trans_eq (by ring)

#print axioms approx_first
#print axioms square_bound
#print axioms pair_main
end HilbertPairSquares
