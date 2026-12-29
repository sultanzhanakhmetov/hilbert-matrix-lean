import DualHahnBeta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open MeasureTheory Set Filter Finset
open scoped Topology
namespace DualHahnBetaRatio
open DualHahnBeta
set_option maxHeartbeats 1000000

/-- A uniform algebraic majorant for the binomial kernel, obtained from
exp(-z) ≤ z^(-1/2), not from a hypergeometric connection formula. -/
theorem binomial_decay (n : ℕ) (hn : 0<n) {t u : ℝ}
    (ht : t ∈ Ioo (0:ℝ) 1) (hu : u ∈ Ioo (0:ℝ) 1) :
    (1-t*u)^n ≤ (n:ℝ)^(-1/2:ℝ)*t^(-1/2:ℝ)*u^(-1/2:ℝ) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  let z := (n:ℝ)*(t*u)
  have hz : 0<z := mul_pos hn' (mul_pos ht.1 hu.1)
  have hzn : z≤(n:ℝ) := by
    dsimp [z]
    have H : t*u≤1 := by nlinarith [mul_le_mul_of_nonneg_left hu.2.le ht.1.le,ht.2]
    nlinarith [mul_le_mul_of_nonneg_left H hn'.le]
  have E : z/(n:ℝ)=t*u := by dsimp [z]; field_simp
  have H := Real.one_sub_div_pow_le_exp_neg hzn
  rw [E] at H
  have Hsqrt : Real.sqrt z≤1+z := by
    rw [Real.sqrt_le_iff]
    constructor
    · linarith
    · nlinarith [sq_nonneg z]
  have Hexp : Real.sqrt z≤Real.exp z := Hsqrt.trans (by simpa [add_comm] using Real.add_one_le_exp z)
  have Hinv : Real.exp (-z)≤z^(-1/2:ℝ) := by
    rw [Real.exp_neg,show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg hz.le,← Real.sqrt_eq_rpow]
    exact (inv_le_inv₀ (Real.exp_pos z) (Real.sqrt_pos.2 hz)).2 Hexp
  have Hpow : z^(-1/2:ℝ) = (n:ℝ)^(-1/2:ℝ)*t^(-1/2:ℝ)*u^(-1/2:ℝ) := by
    dsimp [z]
    rw [Real.mul_rpow hn'.le (mul_nonneg ht.1.le hu.1.le),Real.mul_rpow ht.1.le hu.1.le]
    ring
  exact H.trans (Hinv.trans_eq Hpow)

theorem kernel_decay (c a : ℝ) (hc : 1/2<c) (ha : 0<a) (n : ℕ) (hn : 0<n)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    kernel c a n t ≤ ((n:ℝ)^(-1/2:ℝ)*t^(-1/2:ℝ))*beta (c-1/2) a := by
  rw [← weight_integral (c-1/2) a (by linarith) ha,← integral_const_mul]
  unfold kernel
  apply setIntegral_mono_on (kernel_integrable c a (by linarith) ha n t)
    ((weight_integrable (c-1/2) a (by linarith) ha).const_mul _) measurableSet_Ioo
  intro u hu
  have E : u^(-1/2:ℝ)*weight c a u=weight (c-1/2) a u := by
    unfold weight
    rw [show c-1/2-1=(-1/2)+(c-1) by ring,Real.rpow_add hu.1]
    ring
  have H := mul_le_mul_of_nonneg_right (binomial_decay n hn ht hu) (weight_pos c a hu).le
  rw [mul_assoc, E] at H
  exact H

theorem kernel_lower (c a : ℝ) (hc : 0<c) (ha : 0<a) (n : ℕ)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (1-t)^n*beta c a ≤ kernel c a n t := by
  rw [← weight_integral c a hc ha,← integral_const_mul]
  unfold kernel
  apply setIntegral_mono_on ((weight_integrable c a hc ha).const_mul _)
    (kernel_integrable c a hc ha n t) measurableSet_Ioo
  intro u hu
  apply mul_le_mul_of_nonneg_right _ (weight_pos c a hu).le
  apply pow_le_pow_left₀ (sub_nonneg.mpr ht.2.le)
  nlinarith [mul_le_mul_of_nonneg_left hu.2.le ht.1.le]

/-- A lower bound using only the interval t∈(0,1/(2n)).
The exponent b≤1 is satisfied by the reference shift α=1/2. -/
theorem double_lower (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hb1 : b≤1) (hc : 0<c)
    (n : ℕ) (hn : 0<n) :
    (beta c a/2/a)*(1/(2*(n:ℝ)))^a ≤ doubleIntegral a b c n := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hn1 : 1≤(n:ℝ) := by exact_mod_cast hn
  let L : ℝ := 1/(2*(n:ℝ))
  have hL : 0<L := by unfold L; positivity
  have hL1 : L≤1 := by dsimp [L]; rw [div_le_one (by positivity)]; linarith
  have hsmall : (Ioo (0:ℝ) L) ⊆ Ioo 0 1 := by intro t ht; exact ⟨ht.1,ht.2.trans_le hL1⟩
  have HI : IntegrableOn (fun t : ℝ => t^(a-1)) (Ioo 0 L) := by
    rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have HD := double_integrable a b c ha hb hc n
  have Hsmall : (∫ t in Ioo (0:ℝ) L, (beta c a/2)*t^(a-1)) ≤
      ∫ t in Ioo (0:ℝ) L, kernel c a n t*weight a b t := by
    apply setIntegral_mono_on (HI.const_mul _) (HD.mono_set hsmall) measurableSet_Ioo
    intro t ht
    have ht' := hsmall ht
    have htL : (n:ℝ)*t≤1/2 := by
      have H := (lt_div_iff₀ (show 0<2*(n:ℝ) by positivity)).mp ht.2
      nlinarith
    have hBern := one_add_mul_sub_le_pow (a:=1-t) (by linarith [ht'.2] : (-1:ℝ)≤1-t) n
    have hpow : (1/2:ℝ)≤(1-t)^n := by nlinarith
    have hw : t^(a-1)≤weight a b t := by
      unfold weight
      have H : (1:ℝ)≤(1-t)^(b-1) := by
        calc
          1 = (1-t)^(0:ℝ) := (Real.rpow_zero _).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (sub_pos.mpr ht'.2) (by linarith [ht'.1]) (by linarith)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left H (Real.rpow_nonneg ht.1.le _)
    have hk := (mul_le_mul_of_nonneg_right hpow (beta_pos hc ha).le).trans
      (kernel_lower c a hc ha n ht')
    have hk' : beta c a/2≤kernel c a n t := by linarith
    exact mul_le_mul hk' hw (Real.rpow_nonneg ht.1.le _) (kernel_nonneg c a n ht')
  have Hmon : (∫ t in Ioo (0:ℝ) L, kernel c a n t*weight a b t)≤doubleIntegral a b c n := by
    unfold doubleIntegral
    apply setIntegral_mono_set HD _ (ae_of_all _ (fun x hx => hsmall hx))
    filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioo] with t ht
    exact mul_nonneg (kernel_nonneg c a n ht) (weight_pos a b ht).le
  rw [integral_const_mul,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hL.le,integral_rpow (Or.inl (by linarith : -1<a-1))] at Hsmall
  have E : (a-1)+1=a := by ring
  rw [E,Real.zero_rpow ha.ne',sub_zero] at Hsmall
  have H := Hsmall.trans Hmon
  change (beta c a/2)*(L^a/a)≤_ at H
  convert H using 1 <;> dsimp [L] <;> ring

theorem weight_shift (a b h : ℝ) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    weight a (b+h) t=weight a b t*(1-t)^h := by
  unfold weight
  rw [show b+h-1=b-1+h by ring,Real.rpow_add (sub_pos.mpr ht.2)]
  ring

theorem shift_bernoulli (h : ℝ) (hh : 0≤h) (m : ℕ) (hm : h≤m)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    0≤1-(1-t)^h ∧ 1-(1-t)^h≤(m:ℝ)*t := by
  have H0 : 0<1-t := sub_pos.mpr ht.2
  have H1 : 1-t≤1 := by linarith [ht.1]
  constructor
  · rw [sub_nonneg]
    calc
      _ ≤ (1:ℝ)^h := Real.rpow_le_rpow H0.le H1 hh
      _ = 1 := Real.one_rpow _
  · have H := Real.rpow_le_rpow_of_exponent_ge H0 H1 hm
    rw [Real.rpow_natCast] at H
    have H' := one_add_mul_sub_le_pow (a:=1-t) (by linarith : (-1:ℝ)≤1-t) m
    linarith

/-- Quantitative comparison of two beta integrals:
only the reference exponent b controls the concentration at zero. -/
theorem double_difference (a b c h : ℝ) (ha : 0<a) (hb : 0<b) (hc : 1/2<c)
    (hh : 0≤h) (m : ℕ) (hm : h≤m) (n : ℕ) (hn : 0<n) :
    0≤doubleIntegral a b c n-doubleIntegral a (b+h) c n ∧
    doubleIntegral a b c n-doubleIntegral a (b+h) c n ≤
      (m:ℝ)*(n:ℝ)^(-1/2:ℝ)*beta (c-1/2) a*beta (a+1/2) b := by
  have H1 := double_integrable a b c ha hb (by linarith) n
  have H2 := double_integrable a (b+h) c ha (by linarith) (by linarith) n
  unfold doubleIntegral
  rw [← integral_sub H1 H2]
  constructor
  · apply setIntegral_nonneg measurableSet_Ioo
    intro t ht
    rw [weight_shift a b h ht]
    have E : kernel c a n t * weight a b t -
        kernel c a n t*(weight a b t*(1-t)^h) =
        (kernel c a n t*weight a b t)*(1-(1-t)^h) := by ring
    rw [E]
    exact mul_nonneg (mul_nonneg (kernel_nonneg c a n ht) (weight_pos a b ht).le)
      (shift_bernoulli h hh m hm ht).1
  · rw [← weight_integral (a+1/2) b (by positivity) hb,← integral_const_mul]
    apply setIntegral_mono_on (H1.sub H2)
      ((weight_integrable (a+1/2) b (by positivity) hb).const_mul _) measurableSet_Ioo
    intro t ht
    change kernel c a n t*weight a b t-kernel c a n t*weight a (b+h) t ≤ _
    rw [weight_shift a b h ht]
    have E : kernel c a n t*weight a b t-kernel c a n t*(weight a b t*(1-t)^h) =
        (kernel c a n t*(1-(1-t)^h))*weight a b t := by ring
    rw [E]
    have HK := kernel_decay c a hc ha n hn ht
    have HB := shift_bernoulli h hh m hm ht
    have H := mul_le_mul HK HB.2 HB.1
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg ht.1.le _))
        (beta_pos (by linarith : 0<c-1/2) ha).le)
    have H' := mul_le_mul_of_nonneg_right H (weight_pos a b ht).le
    have E' : t^(-1/2:ℝ)*t*weight a b t=weight (a+1/2) b t := by
      unfold weight
      rw [show a+1/2-1=(-1/2)+1+(a-1) by ring,Real.rpow_add ht.1,Real.rpow_add ht.1,Real.rpow_one]
      ring
    calc
      _ ≤ (((n:ℝ)^(-1/2:ℝ)*t^(-1/2:ℝ))*beta (c-1/2) a*((m:ℝ)*t))*weight a b t := H'
      _ = _ := by rw [← E']; ring


/-- The ratio of the two positive integrals tends to one, with a power
saving of exponent 1/2-a in the relative error. -/
theorem double_ratio_limit (a b c h : ℝ) (ha : 0<a) (ha1 : a<1/2)
    (hb : 0<b) (hb1 : b≤1) (hc : 1/2<c) (hh : 0≤h) :
    Tendsto (fun n : ℕ => doubleIntegral a (b+h) c n/doubleIntegral a b c n) atTop (𝓝 1) := by
  obtain ⟨m,hm⟩ := exists_nat_ge h
  let C := beta c a/2/a*(1/2:ℝ)^a
  let K := (m:ℝ)*beta (c-1/2) a*beta (a+1/2) b
  have hC : 0<C := by
    unfold C
    exact mul_pos (div_pos (div_pos (beta_pos (by linarith : 0<c) ha) (by norm_num)) ha)
      (Real.rpow_pos_of_pos (by norm_num) _)
  have Hlower (n : ℕ) (hn : 0<n) : C*(n:ℝ)^(-a)≤doubleIntegral a b c n := by
    have H := double_lower a b c ha hb hb1 (by linarith) n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have E : (1/(2*(n:ℝ)))^a=(1/2:ℝ)^a*(n:ℝ)^(-a) := by
      rw [show 1/(2*(n:ℝ))=(1/2)*(n:ℝ)⁻¹ by field_simp,Real.mul_rpow (by norm_num) (inv_nonneg.mpr hn'.le),
        Real.inv_rpow hn'.le,Real.rpow_neg hn'.le]
    rw [E] at H
    unfold C
    linarith only [H]
  have HDpos (n : ℕ) (hn : 0<n) : 0<doubleIntegral a b c n :=
    (mul_pos hC (Real.rpow_pos_of_pos (by exact_mod_cast hn) _)).trans_le (Hlower n hn)
  have Hbound (n : ℕ) (hn : 0<n) :
      0≤1-doubleIntegral a (b+h) c n/doubleIntegral a b c n ∧
      1-doubleIntegral a (b+h) c n/doubleIntegral a b c n≤K/C*(n:ℝ)^(a-1/2) := by
    have H := double_difference a b c h ha hb hc hh m hm n hn
    have hn' : 0<(n:ℝ) := by exact_mod_cast hn
    have HD := HDpos n hn
    have E : 1-doubleIntegral a (b+h) c n/doubleIntegral a b c n =
        (doubleIntegral a b c n-doubleIntegral a (b+h) c n)/doubleIntegral a b c n := by
      field_simp [HD.ne']
    rw [E]
    refine ⟨div_nonneg H.1 HD.le,?_⟩
    have HK : (m:ℝ)*(n:ℝ)^(-1/2:ℝ)*beta (c-1/2) a*beta (a+1/2) b =
        K*(n:ℝ)^(-1/2:ℝ) := by unfold K; ring
    rw [HK] at H
    have Hlo : 0<C*(n:ℝ)^(-a) := mul_pos hC (Real.rpow_pos_of_pos hn' _)
    calc
      _ ≤ (doubleIntegral a b c n-doubleIntegral a (b+h) c n)/(C*(n:ℝ)^(-a)) :=
        div_le_div_of_nonneg_left H.1 Hlo (Hlower n hn)
      _ ≤ (K*(n:ℝ)^(-1/2:ℝ))/(C*(n:ℝ)^(-a)) := div_le_div_of_nonneg_right H.2 Hlo.le
      _ = _ := by
        rw [mul_div_mul_comm,← Real.rpow_sub hn']
        congr 1
        ring
  have HT : Tendsto (fun n : ℕ => K/C*(n:ℝ)^(a-1/2)) atTop (𝓝 0) := by
    have H := (tendsto_rpow_neg_atTop (show 0<1/2-a by linarith)).comp
      tendsto_natCast_atTop_atTop
    have H' := H.const_mul (K/C)
    simpa [Function.comp_def,show -(1/2-a)=a-1/2 by ring] using H'
  have HH : Tendsto (fun n : ℕ => 1-doubleIntegral a (b+h) c n/doubleIntegral a b c n) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ HT
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (Hbound n hn).1
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (Hbound n hn).2
  have H := tendsto_const_nhds.sub HH (f:=fun _ : ℕ => (1:ℝ))
  simpa using H

/-- Direct beta-integral derivation of the relative imaginary-frequency
asymptotic needed in Lemma 3.2. It requires neither a transfer theorem
for singularities nor separate asymptotics of the individual q_n. -/
theorem q_ratio_limit (α s : ℝ) (hα : 1/2≤α) (hs : 0<s) (hs' : s<1/2) :
    Tendsto (fun n : ℕ => DualHahnCore.q α (-s^2) n/DualHahnCore.q (1/2) (-s^2) n)
      atTop (𝓝 (Real.Gamma α*Real.Gamma s/(Real.Gamma (1/2)*Real.Gamma (α-1/2+s)))) := by
  let a := 1/2-s
  let b := s
  let c := 1/2+s
  let h := α-1/2
  have ha : 0<a := by dsimp [a]; linarith
  have ha1 : a<1/2 := by dsimp [a]; linarith
  have hc : 1/2<c := by dsimp [c]; linarith
  have hc' : 0<c := by linarith
  have hh : 0≤h := by dsimp [h]; linarith
  have hab : a+c=1 := by dsimp [a,c]; ring
  have hαa : a<α := by linarith
  have hβ : 0<b+h := by dsimp [b]; linarith
  have H := (double_ratio_limit a b c h ha ha1 hs (by linarith [hs']) hc hh).const_mul
    (beta a b/beta a (b+h))
  have E (n : ℕ) : DualHahnCore.q α (-s^2) n/DualHahnCore.q (1/2) (-s^2) n =
      (beta a b/beta a (b+h))*(doubleIntegral a (b+h) c n/doubleIntegral a b c n) := by
    have E0 : -(c-1/2)^2 = -s^2 := by dsimp [c]; ring
    rw [← E0,q_beta a c α ha hc' hαa hab,q_beta a c (1/2) ha hc' ha1 hab]
    rw [show α-a=b+h by dsimp [a,b,h]; ring,show 1/2-a=b by dsimp [a,b]; ring]
    field_simp [(beta_pos ha hs).ne',(beta_pos ha hβ).ne',(beta_pos hc' ha).ne']
    <;> ring
  have EG : beta a b/beta a (b+h)=Real.Gamma α*Real.Gamma s/(Real.Gamma (1/2)*Real.Gamma (α-1/2+s)) := by
    unfold beta
    rw [show a+b=1/2 by dsimp [a,b]; ring,show a+(b+h)=α by dsimp [a,b,h]; ring,
      show b+h=α-1/2+s by dsimp [b,h]; ring]
    change _ = _
    field_simp [(Real.Gamma_pos_of_pos ha).ne',(Real.Gamma_pos_of_pos (by norm_num : 0<(1/2:ℝ))).ne',
      (Real.Gamma_pos_of_pos (show 0<α by linarith)).ne',
      (Real.Gamma_pos_of_pos (show 0<α-1/2+s by linarith)).ne']
    <;> ring
  simp only [mul_one] at H
  simp_rw [E]
  rw [← EG]
  exact H


theorem q_reference_pos (s : ℝ) (hs : 0<s) (hs' : s<1/2) (n : ℕ) (hn : 0<n) :
    0<DualHahnCore.q (1/2) (-s^2) n := by
  let a := 1/2-s
  let c := 1/2+s
  have ha : 0<a := by dsimp [a]; linarith
  have ha' : a<1/2 := by dsimp [a]; linarith
  have hc : 0<c := by dsimp [c]; positivity
  have hac : a+c=1 := by dsimp [a,c]; ring
  have E : -(c-1/2)^2= -s^2 := by dsimp [c]; ring
  rw [← E,q_beta a c (1/2) ha hc ha' hac,show 1/2-a=s by dsimp [a]; ring]
  apply div_pos _ (mul_pos (beta_pos ha hs) (beta_pos hc ha))
  have H := double_lower a s c ha hs (by linarith) hc n hn
  exact (mul_pos (div_pos (div_pos (beta_pos hc ha) (by norm_num)) ha)
    (Real.rpow_pos_of_pos (by positivity) _)).trans_le H

theorem q_log_ratio_limit (α s : ℝ) (hα : 1/2≤α) (hs : 0<s) (hs' : s<1/2) :
    Tendsto (fun n => Real.log (DualHahnCore.q α (-s^2) n)-
      Real.log (DualHahnCore.q (1/2) (-s^2) n)) atTop
      (𝓝 (Real.log (Real.Gamma α*Real.Gamma s/(Real.Gamma (1/2)*Real.Gamma (α-1/2+s))))) := by
  let C := Real.Gamma α*Real.Gamma s/(Real.Gamma (1/2)*Real.Gamma (α-1/2+s))
  have hC : 0<C := div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hs))
    (mul_pos (Real.Gamma_pos_of_pos (by norm_num)) (Real.Gamma_pos_of_pos (by linarith)))
  have H : Tendsto (fun n : ℕ => DualHahnCore.q α (-s^2) n/DualHahnCore.q (1/2) (-s^2) n) atTop (𝓝 C) :=
    q_ratio_limit α s hα hs hs'
  have Hpos : ∀ᶠ n : ℕ in atTop, 0<DualHahnCore.q α (-s^2) n/DualHahnCore.q (1/2) (-s^2) n :=
    H.eventually (Ioi_mem_nhds hC)
  have HT := (Real.continuousAt_log hC.ne').tendsto.comp H
  apply HT.congr'
  filter_upwards [Hpos,eventually_gt_atTop (0:ℕ)] with n hn hn'
  have hD := q_reference_pos s hs hs' n hn'
  have hN : 0<DualHahnCore.q α (-s^2) n := (div_pos_iff_of_pos_right hD).mp hn
  exact Real.log_div hN.ne' hD.ne'

#print axioms q_log_ratio_limit
#print axioms double_ratio_limit
#print axioms q_ratio_limit
#print axioms binomial_decay
#print axioms kernel_decay
#print axioms double_lower
#print axioms double_difference
end DualHahnBetaRatio
