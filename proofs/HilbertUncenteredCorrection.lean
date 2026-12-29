import HilbertCorrectionProduct
open Filter Set
open scoped Topology
namespace HilbertUncenteredCorrection
open HilbertStatement HilbertCorrectionProduct
set_option maxHeartbeats 1000000

theorem correction (α β:ℝ) (hα:1/2≤α) (hβ:1<β) :
    ∃ C≥0,∀ᶠ n:ℕ in atTop,
      let a:=frequency β
      let κ:=exponent a
      let σ:=(α-1)/2
      let φ:=a*Real.log (n:ℝ)+theta α a β
      |(n:ℝ)^(-κ)*detHilbert n α β -
        (A α a β*Real.cos φ+σ*A α a β/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ))|≤C/(n:ℝ)^2 := by
  let a:=frequency β
  let κ:=exponent a
  let σ:=(α-1)/2
  let A0:=A α a β
  let θ:=theta α a β
  have hA:0<A0:=amplitude_pos hα (frequency_pos hβ) (by linarith)
  obtain ⟨_,C0,hC0,n0,H0⟩:=HilbertTheorem11.theorem11 α β hα hβ
  obtain ⟨M,hM,HM⟩:=product_taylor κ a
  obtain ⟨P,hP,HP⟩:=power_bound κ
  let C:=4*P*C0+A0*M*σ^2
  refine ⟨C,by dsimp [C];positivity,?_⟩
  filter_upwards [eventually_ge_atTop n0,(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*|σ|+1)] with n hn0 hn
  let N:=(n:ℝ)+σ
  let x:=σ/(n:ℝ)
  let φ:=a*Real.log (n:ℝ)+θ
  let D:=detHilbert n α β
  have hnpos:0<(n:ℝ):=by linarith [abs_nonneg σ]
  have hxabs:|x|≤1/2:=by
    rw [show x=σ/(n:ℝ) from rfl,abs_div,abs_of_pos hnpos]
    apply (div_le_iff₀ hnpos).2
    linarith
  have hx:x∈Icc (-(1/2):ℝ) (1/2) := abs_le.mp hxabs
  have h1x:0<1+x:=by linarith [hx.1]
  have hN:0<N:=by dsimp [N];linarith [le_abs_self (-σ),abs_neg σ]
  have HN: N=(n:ℝ)*(1+x):=by dsimp [N,x];field_simp [hnpos.ne']
  have HN2:(n:ℝ)^2≤4*N^2:=by
    have Hhalf:(n:ℝ)/2≤N:=by dsimp [N];linarith [neg_abs_le σ]
    nlinarith [mul_nonneg (sub_nonneg.mpr Hhalf) (show 0≤N+(n:ℝ)/2 by positivity)]
  have Hmain:= (H0 n hn0).2
  change |N^(-κ)*D-A0*Real.cos (a*Real.log N+θ)|≤C0/N^2 at Hmain
  have Hphase:a*Real.log N+θ=φ+a*Real.log (1+x):=by rw [HN,Real.log_mul hnpos.ne' h1x.ne'];dsimp [φ];ring
  rw [Hphase] at Hmain
  have Hscale:(1+x)^κ*(N^(-κ)*D)=(n:ℝ)^(-κ)*D:=by
    rw [HN,Real.mul_rpow hnpos.le h1x.le]
    rw [show (1+x)^κ*((n:ℝ)^(-κ)*(1+x)^(-κ)*D)=((1+x)^κ*(1+x)^(-κ))*((n:ℝ)^(-κ)*D) by ring,
      ← Real.rpow_add h1x,add_neg_cancel,Real.rpow_zero,one_mul]
  have Herror:|(n:ℝ)^(-κ)*D-A0*((1+x)^κ*Real.cos (φ+a*Real.log (1+x)))|≤4*P*C0/(n:ℝ)^2:=by
    rw [← Hscale,show (1+x)^κ*(N^(-κ)*D)-A0*((1+x)^κ*Real.cos (φ+a*Real.log (1+x)))=
      (1+x)^κ*(N^(-κ)*D-A0*Real.cos (φ+a*Real.log (1+x))) by ring,abs_mul]
    refine (mul_le_mul (HP x hx) Hmain (abs_nonneg _) hP).trans ?_
    have Hpos:0≤P*C0:=mul_nonneg hP hC0
    rw [show P*(C0/N^2)=P*C0/N^2 by ring]
    apply (div_le_div_iff₀ (sq_pos_of_pos hN) (sq_pos_of_pos hnpos)).2
    nlinarith [mul_le_mul_of_nonneg_left HN2 Hpos]
  have Ht:|A0*((1+x)^κ*Real.cos (φ+a*Real.log (1+x)))-
    A0*(Real.cos φ+x*(κ*Real.cos φ-a*Real.sin φ))|≤A0*M*σ^2/(n:ℝ)^2:=by
    rw [← mul_sub,abs_mul,abs_of_pos hA]
    refine (mul_le_mul_of_nonneg_left (HM φ x hx) hA.le).trans_eq ?_
    unfold x
    rw [div_pow]
    ring
  change |(n:ℝ)^(-κ)*D-(A0*Real.cos φ+σ*A0/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ))|≤C/(n:ℝ)^2
  rw [show A0*Real.cos φ+σ*A0/(n:ℝ)*(κ*Real.cos φ-a*Real.sin φ)=A0*(Real.cos φ+x*(κ*Real.cos φ-a*Real.sin φ)) by unfold x;ring]
  calc
    _ ≤ |(n:ℝ)^(-κ)*D-A0*((1+x)^κ*Real.cos (φ+a*Real.log (1+x)))|+
        |A0*((1+x)^κ*Real.cos (φ+a*Real.log (1+x)))-A0*(Real.cos φ+x*(κ*Real.cos φ-a*Real.sin φ))|:=abs_sub_le _ _ _
    _ ≤ _ := (add_le_add Herror Ht).trans_eq (by dsimp [C];ring)

#print axioms correction
end HilbertUncenteredCorrection
