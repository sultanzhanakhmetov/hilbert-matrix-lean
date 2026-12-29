import HilbertPollaczekComplex
import HilbertDarbouxUnknownLimit
open Filter Set Complex
open scoped Topology
namespace HilbertPollaczekBoundary
open HilbertPollaczekComplex HilbertCenteredBinomial HilbertDarbouxGeneratingLimit HilbertAbelPhaseUniqueness HilbertDarbouxUnknownLimit
set_option maxHeartbeats 1000000

theorem even_sum (a r : ℝ) (hr : 0≤r) (hr1 : r<1) :
    (∑' n : ℕ,(DualHahnCore.q (1/2) (a^2) n:ℂ)*((r:ℂ)^2)^n)=
       (1/2:ℂ)*(K a (I*(r:ℂ))+K a (-(I*(r:ℂ)))) := by
  let Z := I*(r:ℂ)
  have hz : ‖Z‖<1 := by dsimp [Z];rw [norm_mul,norm_I,one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg hr];exact hr1
  have hzn : ‖-Z‖<1 := by simpa using hz
  have HP := (pseries_hassum a Z hz).summable
  have HN := (pseries_hassum a (-Z) hzn).summable
  let A := fun n : ℕ => (ReferencePollaczek.p a n:ℂ)*Z^n+(ReferencePollaczek.p a n:ℂ)*(-Z)^n
  have HS : Summable A := HP.add HN
  have he : Function.Injective (fun n : ℕ => 2*n) := by intro a b h;change 2*a=2*b at h;omega
  have ho : Function.Injective (fun n : ℕ => 2*n+1) := by intro a b h;change 2*a+1=2*b+1 at h;omega
  have H := tsum_even_add_odd (HS.comp_injective he) (HS.comp_injective ho)
  have HA : (∑' n, A n)=K a Z+K a (-Z) := by
    unfold A
    rw [HP.tsum_add HN,p_generating_complex a Z hz,p_generating_complex a (-Z) hzn]
  have EE (n : ℕ) : A (2*n)=2*((DualHahnCore.q (1/2) (a^2) n:ℂ)*((r:ℂ)^2)^n) := by
    unfold A Z
    rw [show (-(I*(r:ℂ)))^(2*n)=(I*(r:ℂ))^(2*n) by rw [pow_mul,pow_mul];congr 1;ring,
      mul_pow,pow_mul,I_sq,← mul_assoc,← mul_assoc,← add_mul]
    have Hq := ReferencePollaczek.reference_polynomial a n
    unfold ReferencePollaczek.s at Hq
    have HC : ((-1:ℂ)^n)*(ReferencePollaczek.p a (2*n):ℂ)=(DualHahnCore.q (1/2) (a^2) n:ℂ) := by exact_mod_cast Hq
    rw [← HC]
    ring
  have EO (n : ℕ) : A (2*n+1)=0 := by
    unfold A
    rw [pow_succ,pow_succ,show (-Z)^(2*n)=Z^(2*n) by rw [pow_mul,pow_mul];congr 1;ring]
    ring
  simp_rw [EE,EO,tsum_mul_left,tsum_zero,add_zero,HA] at H
  linear_combination H/2

theorem K_pos_imag (a r : ℝ) : K a (I*(r:ℂ))=
    (1+(r:ℂ))^(-v a)*(1-(r:ℂ))^(-s a) := by
  unfold K
  rw [show I*(I*(r:ℂ))=-(r:ℂ) by rw [← mul_assoc,← pow_two,I_sq,neg_one_mul],sub_neg_eq_add,← sub_eq_add_neg]

theorem K_neg_imag (a r : ℝ) : K a (-(I*(r:ℂ)))=
    (1-(r:ℂ))^(-v a)*(1+(r:ℂ))^(-s a) := by
  unfold K
  rw [show I*(-(I*(r:ℂ)))=(r:ℂ) by rw [mul_neg,← mul_assoc,← pow_two,I_sq,neg_one_mul,neg_neg]]

noncomputable def r (ε : ℝ) := Real.sqrt (1-ε)

theorem r_pos (ε : ℝ) (he1 : ε<1) : 0<r ε := Real.sqrt_pos.2 (by linarith)
theorem r_lt_one (ε : ℝ) (he : 0<ε) (he1 : ε<1) : r ε<1 := by
  unfold r
  exact (Real.sqrt_lt_sqrt (by linarith : 0≤1-ε) (by linarith : 1-ε<1)).trans_eq Real.sqrt_one

theorem split_singular (a ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (Real.sqrt ε:ℂ)*K a (I*(r ε:ℂ))=
      p (-a) ε*(1+(r ε:ℂ))^(s a-v a) := by
  have hr := r_pos ε he1
  have hr1 := r_lt_one ε he he1
  have hplus : 0<1+r ε := by positivity
  have hminus : 0<1-r ε := by linarith
  have Hprod : (1-r ε)*(1+r ε)=ε := by
    have H := Real.sq_sqrt (show 0≤1-ε by linarith)
    dsimp [r]
    nlinarith
  have Em : 1-r ε=ε/(1+r ε) := (eq_div_iff hplus.ne').2 Hprod
  have Hp : (1-(r ε:ℂ))^(-s a)=(ε:ℂ)^(-s a)*(1+(r ε:ℂ))^(s a) := by
    rw [← ofReal_one,← ofReal_sub,Em,div_eq_mul_inv,ofReal_mul,
      mul_cpow_ofReal_nonneg he.le (inv_nonneg.mpr hplus.le),ofReal_inv,inv_cpow]
    · rw [cpow_neg (((1+r ε:ℝ):ℂ)) (s a),inv_inv]
      push_cast
      rfl
    · rw [arg_ofReal_of_nonneg hplus.le]; exact Real.pi_ne_zero.symm
  have H := square_root_factor (-a) ε he
  unfold v at H
  rw [neg_neg] at H
  rw [K_pos_imag,Hp,← H]
  rw [show s a-v a= -v a+s a by ring,cpow_add _ _ (by rw [← ofReal_one,← ofReal_add];exact ofReal_ne_zero.mpr hplus.ne')]
  ring

theorem split_singular_neg (a ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    (Real.sqrt ε:ℂ)*K a (-(I*(r ε:ℂ)))=
      p a ε*(1+(r ε:ℂ))^(v a-s a) := by
  have E : K a (-(I*(r ε:ℂ)))=K (-a) (I*(r ε:ℂ)) := by
    rw [K_neg_imag,K_pos_imag]
    unfold v
    rw [neg_neg]
    ring
  rw [E,split_singular (-a) ε he he1,neg_neg]
  unfold v
  rw [neg_neg]

noncomputable def boundaryPlus (a : ℝ) : ℂ := (1/2:ℂ)*(2:ℂ)^(s a-v a)
noncomputable def boundaryMinus (a : ℝ) : ℂ := (1/2:ℂ)*(2:ℂ)^(v a-s a)

theorem boundary_norm_eq (a ε : ℝ) (he : 0<ε) (he1 : ε<1) :
    normalized (1/2) a ε=(1/2:ℂ)*(p (-a) ε*(1+(r ε:ℂ))^(s a-v a)+
      p a ε*(1+(r ε:ℂ))^(v a-s a)) := by
  have hr := r_pos ε he1
  have hr1 := r_lt_one ε he he1
  have H := even_sum a (r ε) hr.le hr1
  have E : (r ε:ℂ)^2=((1-ε:ℝ):ℂ) := by rw [← ofReal_pow]; congr 1; exact Real.sq_sqrt (by linarith)
  rw [E] at H
  unfold normalized
  rw [H]
  calc
    _ = (1/2:ℂ)*((Real.sqrt ε:ℂ)*K a (I*(r ε:ℂ))+(Real.sqrt ε:ℂ)*K a (-(I*(r ε:ℂ)))) := by ring
    _ = _ := by rw [split_singular a ε he he1,split_singular_neg a ε he he1]

theorem boundary_expansion (a : ℝ) :
    Tendsto (fun ε : ℝ => normalized (1/2) a ε-(boundaryPlus a*p (-a) ε+boundaryMinus a*p a ε))
      (𝓝[>] 0) (𝓝 0) := by
  have H : ContinuousAt (fun ε : ℝ => 1+(r ε:ℂ)) 0 := by unfold r;fun_prop
  have E : (1+(r 0:ℂ))=2 := by norm_num [r]
  have Hpow (c : ℂ) : Tendsto (fun ε : ℝ => (1+(r ε:ℂ))^c-(2:ℂ)^c) (𝓝[>] 0) (𝓝 0) := by
    have HC := H.cpow (show ContinuousAt (fun _ : ℝ => c) 0 from continuousAt_const)
      (by rw [E]; exact ofReal_mem_slitPlane.mpr (by norm_num : 0<(2:ℝ)))
    have HH := HC.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
    rw [E] at HH
    simpa using HH.sub_const ((2:ℂ)^c)
  have Hprod (b : ℝ) (c : ℂ) :
      Tendsto (fun ε : ℝ => p b ε*((1+(r ε:ℂ))^c-(2:ℂ)^c)) (𝓝[>] 0) (𝓝 0) := by
    have HN := (Hpow c).norm
    simp only [norm_zero] at HN
    apply squeeze_zero_norm' _ HN
    filter_upwards [self_mem_nhdsWithin] with ε he
    rw [norm_mul,p_norm b ε he,one_mul]
  have HH := ((Hprod (-a) (s a-v a)).add (Hprod a (v a-s a))).const_mul (1/2:ℂ)
  simp only [add_zero,mul_zero] at HH
  apply HH.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with ε he he1
  rw [boundary_norm_eq a ε he he1]
  unfold boundaryPlus boundaryMinus
  ring

#print axioms even_sum
#print axioms split_singular
#print axioms split_singular_neg
#print axioms boundary_norm_eq
#print axioms boundary_expansion
end HilbertPollaczekBoundary
