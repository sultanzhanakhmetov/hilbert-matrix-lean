import HilbertClosedConstantIntegral
import HilbertMellinIntegrableGeometric
import HilbertMellinScaleReal
open Set Filter MeasureTheory
namespace HilbertClosedConstantMellinTerms
open HilbertClosedConstantIntegral HilbertMellinIntegrableGeometric HilbertMellinScaleReal HilbertWeightedMellinSeries
set_option maxHeartbeats 1300000

theorem aa_eq (t:ℝ) (ht:0<t):aa t=Real.exp (-t/2)/(1-Real.exp (-t)):=by
  unfold aa
  have E:2*Real.sinh (t/2)=Real.exp (t/2)*(1-Real.exp (-t)):=by
    rw [Real.sinh_eq,mul_sub,mul_one,← Real.exp_add,show t/2+(-t)= - (t/2) by ring];ring
  rw [E,mul_inv,←Real.exp_neg,div_eq_mul_inv]
  ring

theorem bb_eq (t:ℝ) (ht:0<t):bb t=2*G 1 (2*t):=by
  unfold bb G
  rw [neg_one_mul, Real.exp_neg]
  have H:Real.exp (2*t)≠0:=(Real.exp_pos _).ne'
  have H2:Real.exp (2*t)-1≠0:=by have:=Real.one_lt_exp_iff.mpr (show 0<2*t by linarith);linarith
  field_simp [H,H2]
  <;> ring

theorem aa_sq (t:ℝ) (ht:0<t):aa t^2=G 1 t+W 1 t:=by
  rw [aa_eq t ht]
  unfold G W
  rw [neg_one_mul,div_pow,← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-t/2)=-t by norm_num;ring]
  have H:1-Real.exp (-t)≠0:=(sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).ne'
  field_simp [H]
  <;> ring

theorem aa_zz (t:ℝ) (ht:0<t):aa t*zz t=G 1 t:=by
  rw [aa_eq t ht]
  unfold G zz
  rw [neg_one_mul,div_mul_eq_mul_div,← Real.exp_add,show -t/2+-t/2=-t by ring]

theorem G_sq (t:ℝ):G 1 t^2=W 1 t:=by
  unfold G W
  rw [neg_one_mul,div_pow,pow_two (Real.exp (-t))]

theorem aa_bb (t:ℝ) (ht:0<t):aa t*bb t=2*(W (1/4) (2*t)+W (3/4) (2*t)):=by
  rw [aa_eq t ht,bb_eq t ht]
  unfold G W
  rw [neg_one_mul,show -(1/4:ℝ)*(2*t)=-t/2 by ring,show -(3/4:ℝ)*(2*t)=-t/2+(-t) by ring,Real.exp_add,show -(2*t)=(-t)+(-t) by ring,Real.exp_add]
  have H:Real.exp (-t)<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have H2:Real.exp (-t)*Real.exp (-t)<1:=by nlinarith [Real.exp_pos (-t),mul_pos (Real.exp_pos (-t)) (sub_pos.mpr H)]
  have hd:1-Real.exp (-t)*Real.exp (-t)≠0:=(sub_pos.mpr H2).ne'
  have hd':(1-Real.exp (-t)*Real.exp (-t))^2≠0:=pow_ne_zero 2 hd
  field_simp [(sub_pos.mpr H).ne',hd,hd']
  <;> ring_nf
  rw [show 1-Real.exp (-t)^2*2+Real.exp (-t)^4=(1-Real.exp (-t)^2)^2 by ring]
  have H3:1-Real.exp (-t)^2≠0:=by rw [pow_two];exact hd
  field_simp [H3]
  <;> ring

theorem ff_terms (t:ℝ) (ht:0<t):ff t=
    3/2*W 1 t+1/2*G 1 t-1/2*Real.exp (-t)
    -4*(W (1/4) (2*t)+W (3/4) (2*t))+2*W 1 (2*t):=by
  rw [ff_expand t ht,aa_sq t ht,aa_zz t ht,show 2*aa t*bb t=2*(aa t*bb t) by ring,aa_bb t ht,bb_eq t ht,show (2*G 1 (2*t))^2=4*(G 1 (2*t))^2 by ring,G_sq]
  unfold zz
  rw [← Real.exp_nat_mul,show ((2:ℕ):ℝ)*(-t/2)=-t by norm_num;ring]
  ring

noncomputable def S (q s:ℝ):ℝ:=∑' n:ℕ,(q+n)^(-s)
noncomputable def WS (q s:ℝ):ℝ:=S q (s-1)-q*S q s

theorem G_eval (q s:ℝ) (hq:0<q) (hs:1<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*G q t)=S q s*Real.Gamma s:=by
  exact HilbertHurwitzMellinSeries.series_integral q s hq hs

theorem W_eval (q s:ℝ) (hq:0<q) (hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*W q t)=WS q s*Real.Gamma s:=by
  exact weighted_integral q s hq hs

theorem ff_integral (s:ℝ) (hs:2<s):
    (∫ t in Ioi (0:ℝ),t^(s-1)*ff t)=
    (3/2*WS 1 s+1/2*S 1 s-1/2-4*(2:ℝ)^(-s)*(WS (1/4) s+WS (3/4) s)+2*(2:ℝ)^(-s)*WS 1 s)*Real.Gamma s:=by
  have H1:IntegrableOn (fun t=>t^(s-1)*W 1 t) (Ioi 0):=W_integrable 1 s (by norm_num) hs
  have H2:IntegrableOn (fun t=>t^(s-1)*G 1 t) (Ioi 0):=G_integrable 1 s (by norm_num) (by linarith)
  have H3:IntegrableOn (fun t=>t^(s-1)*Real.exp (-t)) (Ioi 0):=by
    convert Real.GammaIntegral_convergent (show 0<s by linarith) using 1
    funext t;ring
  have H4:IntegrableOn (fun t=>t^(s-1)*W (1/4) (2*t)) (Ioi 0):=integrable_scale _ s 2 (by norm_num) (W_integrable _ _ (by norm_num) hs)
  have H5:IntegrableOn (fun t=>t^(s-1)*W (3/4) (2*t)) (Ioi 0):=integrable_scale _ s 2 (by norm_num) (W_integrable _ _ (by norm_num) hs)
  have H6:IntegrableOn (fun t=>t^(s-1)*W 1 (2*t)) (Ioi 0):=integrable_scale _ s 2 (by norm_num) H1
  have E:∀ᵐ t∂volume.restrict (Ioi (0:ℝ)), t^(s-1)*ff t=
      (3/2)*(t^(s-1)*W 1 t)+(1/2)*(t^(s-1)*G 1 t)-(1/2)*(t^(s-1)*Real.exp (-t))
      -4*((t^(s-1)*W (1/4) (2*t))+(t^(s-1)*W (3/4) (2*t)))+2*(t^(s-1)*W 1 (2*t)):=by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ff_terms t ht]
    ring
  rw [integral_congr_ae E]
  have E1:IntegrableOn (fun t=>3/2*(t^(s-1)*W 1 t)) (Ioi 0):=H1.const_mul _
  have E2:IntegrableOn (fun t=>1/2*(t^(s-1)*G 1 t)) (Ioi 0):=H2.const_mul _
  have E3:IntegrableOn (fun t=>1/2*(t^(s-1)*Real.exp (-t))) (Ioi 0):=H3.const_mul _
  have E4:IntegrableOn (fun t=>4*((t^(s-1)*W (1/4) (2*t))+(t^(s-1)*W (3/4) (2*t)))) (Ioi 0):=(H4.add H5).const_mul _
  have E6:IntegrableOn (fun t=>2*(t^(s-1)*W 1 (2*t))) (Ioi 0):=H6.const_mul _
  have E12:IntegrableOn (fun t=>3/2*(t^(s-1)*W 1 t)+1/2*(t^(s-1)*G 1 t)) (Ioi 0):=E1.add E2
  have E123:IntegrableOn (fun t=>3/2*(t^(s-1)*W 1 t)+1/2*(t^(s-1)*G 1 t)-1/2*(t^(s-1)*Real.exp (-t))) (Ioi 0):=E12.sub E3
  have E1234:IntegrableOn (fun t=>3/2*(t^(s-1)*W 1 t)+1/2*(t^(s-1)*G 1 t)-1/2*(t^(s-1)*Real.exp (-t))-4*((t^(s-1)*W (1/4) (2*t))+(t^(s-1)*W (3/4) (2*t)))) (Ioi 0):=E123.sub E4
  rw [integral_add E1234 E6,integral_sub E123 E4,integral_sub E12 E3,integral_add E1 E2]
  simp_rw [integral_const_mul]
  rw [integral_add H4 H5, W_eval 1 s (by norm_num) hs,G_eval 1 s (by norm_num) (by linarith)]
  rw [show (∫ t in Ioi (0:ℝ),t^(s-1)*Real.exp (-t))=Real.Gamma s by
      rw [Real.Gamma_eq_integral (by linarith:0<s)];apply integral_congr_ae;filter_upwards with t;ring]
  rw [integral_scale (W (1/4)) s 2 (by norm_num),integral_scale (W (3/4)) s 2 (by norm_num),integral_scale (W 1) s 2 (by norm_num)]
  rw [W_eval (1/4) s (by norm_num) hs,W_eval (3/4) s (by norm_num) hs,W_eval 1 s (by norm_num) hs]
  ring

#print axioms aa_eq
#print axioms bb_eq
#print axioms aa_sq
#print axioms aa_zz
#print axioms G_sq
#print axioms aa_bb
#print axioms ff_terms
#print axioms G_eval
#print axioms W_eval
#print axioms ff_integral
end HilbertClosedConstantMellinTerms
