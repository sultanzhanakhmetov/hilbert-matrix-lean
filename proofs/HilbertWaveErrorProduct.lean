import HilbertLocalProduct
open Filter Set Complex
open scoped Topology
namespace HilbertWaveErrorProduct
open HilbertLocalProduct
set_option maxHeartbeats 1000000

noncomputable def errs (f g : ℝ→ℂ) (x : ℝ) : ℂ := f x+g x+f x*g x

theorem errs_eq (f g : ℝ→ℂ) (x : ℝ) : errs f g x=(1+f x)*(1+g x)-1 := by
  unfold errs;ring

theorem errs_smoothAt (f g : ℝ→ℂ) (x : ℝ) (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x) :
    ContDiffAt ℝ 5 (errs f g) x := (hf.add hg).add (hf.mul hg)

theorem errs_deriv_bound (f g : ℝ→ℂ) (x N C : ℝ) (hN : 1≤N) (hC : 0≤C)
    (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x)
    (Hf : ∀ j≤5, ‖iteratedDeriv j f x‖≤C*(1+|x|)^5/N^2)
    (Hg : ∀ j≤5, ‖iteratedDeriv j g x‖≤C*(1+|x|)^5/N^2)
    (j : ℕ) (hj : j≤5) :
    ‖iteratedDeriv j (errs f g) x‖≤(2*C+32*C^2)*(1+|x|)^10/N^2 := by
  let B := C*(1+|x|)^5/N^2
  have hB : 0≤B := by dsimp [B];positivity
  have hf' : ContDiffAt ℝ j f x := hf.of_le (by exact_mod_cast hj)
  have hg' : ContDiffAt ℝ j g x := hg.of_le (by exact_mod_cast hj)
  have H := local_mul_deriv_bound f g x j hf' hg' B B hB hB
    (fun i hi=>Hf i (hi.trans hj)) (fun i hi=>Hg i (hi.trans hj))
  have H2 : (2:ℝ)^j≤32 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
  unfold errs
  change ‖iteratedDeriv j ((fun x=>f x+g x)+(fun x=>f x*g x)) x‖≤_
  rw [iteratedDeriv_add (hf'.add hg') (hf'.mul hg')]
  change ‖iteratedDeriv j (f+g) x+iteratedDeriv j (fun x=>f x*g x) x‖≤_
  rw [iteratedDeriv_add hf' hg']
  have Hpow : (1+|x|)^5≤(1+|x|)^10 := pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
  have hN2 : 1≤N^2 := by nlinarith
  calc
    _ ≤ ‖iteratedDeriv j f x‖+‖iteratedDeriv j g x‖+‖iteratedDeriv j (fun x=>f x*g x) x‖ :=
      (norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ B+B+32*B*B := add_le_add (add_le_add (Hf j hj) (Hg j hj)) (H.trans (by gcongr))
    _ = (2*C*(1+|x|)^5+32*(C^2*(1+|x|)^10/N^2))/N^2 := by
      dsimp [B]; field_simp;ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (sq_nonneg _)
      have P1 := mul_le_mul_of_nonneg_left Hpow (show 0≤2*C by positivity)
      have P2 : C^2*(1+|x|)^10/N^2≤C^2*(1+|x|)^10 :=
        (div_le_iff₀ (by positivity : 0<N^2)).2 (by
          nlinarith [mul_nonneg (show 0≤C^2*(1+|x|)^10 by positivity) (sub_nonneg.mpr hN2)])
      nlinarith [mul_le_mul_of_nonneg_left P2 (by norm_num : (0:ℝ)≤32)]

theorem multiply_exp_jet (f g : ℝ→ℂ) (x C D c N : ℝ) (p q j : ℕ)
    (hC : 0≤C) (hD : 0≤D) (hN : 0<N) (hj : j≤5)
    (hf : ContDiffAt ℝ 5 f x) (hg : ContDiffAt ℝ 5 g x)
    (Hf : ∀ i≤5, ‖iteratedDeriv i f x‖≤C*(1+|x|)^p/N^2)
    (Hg : ∀ i≤5, ‖iteratedDeriv i g x‖≤D*(1+|x|)^q*Real.exp (-c*|x|)) :
    ‖iteratedDeriv j (fun x=>f x*g x) x‖≤32*C*D*(1+|x|)^(p+q)*Real.exp (-c*|x|)/N^2 := by
  have H := local_mul_deriv_bound f g x j (hf.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj))
    (C*(1+|x|)^p/N^2) (D*(1+|x|)^q*Real.exp (-c*|x|))
    (by positivity) (by positivity) (fun i hi=>Hf i (hi.trans hj)) (fun i hi=>Hg i (hi.trans hj))
  have H2 : (2:ℝ)^j≤32 := (pow_le_pow_right₀ (by norm_num) hj).trans_eq (by norm_num)
  refine H.trans (?_ : _≤_)
  calc
    _ ≤ 32*(C*(1+|x|)^p/N^2)*(D*(1+|x|)^q*Real.exp (-c*|x|)) := by gcongr
    _ = _ := by rw [pow_add];ring

#print axioms errs_deriv_bound
#print axioms multiply_exp_jet
end HilbertWaveErrorProduct
