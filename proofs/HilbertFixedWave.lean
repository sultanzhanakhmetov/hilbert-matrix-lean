import HilbertWaveEntryPointwise
open Filter Set Complex
open scoped Topology ComplexConjugate
namespace HilbertFixedWave
open HilbertWaveLemma HilbertWaveFrequency HilbertWaveDensity HilbertWaveEntryPointwise
set_option maxHeartbeats 1000000

noncomputable def leading (α a:ℝ) (j:ℕ):ℂ := B α a*phase (Real.log (X α j)) a

theorem fixed_error (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ j:ℕ in atTop,1≤X α j ∧
    ‖((Real.sqrt (X α j)*DualHahnCore.q α (a^2) j:ℝ):ℂ)-
      (leading α a j+conj (leading α a j))‖≤C/(X α j)^2 := by
  obtain ⟨D,hD,HD⟩:=wave_lemma α hα
  have HX : Tendsto (X α) atTop atTop := by
    unfold X
    exact tendsto_atTop_add_const_right atTop (α/2) tendsto_natCast_atTop_atTop
  have Hwin : ∀ᶠ j:ℕ in atTop,a≤2*(X α j)^(1/8:ℝ) := by
    have H := (tendsto_rpow_atTop (show 0<(1/8:ℝ) by norm_num)).comp HX
    filter_upwards [H.eventually_ge_atTop a] with j hj
    change a≤(X α j)^(1/8:ℝ) at hj
    linarith
  let C:=1+2*‖B α a‖*D*(1+|a|)^5
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [HD,Hwin,HX.eventually_ge_atTop 1] with j Hj hw hX
  refine ⟨hX,?_⟩
  have Hq : ((Real.sqrt (X α j)*DualHahnCore.q α (a^2) j:ℝ):ℂ)=
      leading α a j*(1+E α j a)+conj (leading α a j*(1+E α j a)) := by
    simpa only [leading,mul_assoc,E_false] using q_scaled α j a hα (Hj.2.2 a ha hw)
  have HE:=Hj.1 a (by simpa [abs_of_pos ha] using hw) 0 (by norm_num)
  rw [iteratedDeriv_zero] at HE
  rw [Hq]
  rw [show leading α a j*(1+E α j a)+conj (leading α a j*(1+E α j a))-
      (leading α a j+conj (leading α a j))=leading α a j*E α j a+conj (leading α a j*E α j a) by
      simp only [map_mul,map_add,map_one];ring]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_conj,norm_mul,leading,norm_mul,phase_norm,mul_one]
  calc
    _ ≤ ‖B α a‖*(D*(1+|a|)^5/(X α j)^2)+‖B α a‖*(D*(1+|a|)^5/(X α j)^2) := by gcongr
    _ = (2*‖B α a‖*D*(1+|a|)^5)/(X α j)^2 := by ring
    _ ≤ _ := by apply div_le_div_of_nonneg_right _ (sq_nonneg _);dsimp [C];linarith

theorem fixed_bound (a α:ℝ) (ha:0<a) (hα:1/2≤α) :
    ∃ C>0,∀ᶠ j:ℕ in atTop, |DualHahnCore.q α (a^2) j|≤C*Real.sqrt (1/X α j) := by
  obtain ⟨A,hA,HA⟩:=fixed_error a α ha hα
  let C:=A+2*‖B α a‖
  refine ⟨C,by positivity,?_⟩
  filter_upwards [HA] with j Hj
  have hX:0<X α j:=by linarith [Hj.1]
  have H0 : A/(X α j)^2≤A := by
    apply div_le_self hA.le
    nlinarith [Hj.1]
  let w:=((Real.sqrt (X α j)*DualHahnCore.q α (a^2) j:ℝ):ℂ)
  let v:=leading α a j+conj (leading α a j)
  have Hv : ‖v‖≤2*‖B α a‖:=by
    unfold v
    refine (norm_add_le _ _).trans_eq ?_
    rw [Complex.norm_conj,leading,norm_mul,phase_norm,mul_one]
    ring
  have Hw : ‖w‖≤C := by
    have H := norm_add_le (w-v) v
    rw [sub_add_cancel] at H
    exact H.trans (add_le_add (Hj.2.trans H0) Hv)
  dsimp [w] at Hw
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at Hw
  have hs : 0<Real.sqrt (X α j):=Real.sqrt_pos.mpr hX
  have HH:|DualHahnCore.q α (a^2) j|≤C/Real.sqrt (X α j):=(le_div_iff₀ hs).mpr (by linarith)
  rw [Real.sqrt_div (by norm_num : 0≤(1:ℝ)),Real.sqrt_one]
  exact HH.trans_eq (by ring)
#print axioms fixed_error
#print axioms fixed_bound
end HilbertFixedWave
