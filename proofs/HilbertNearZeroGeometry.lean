import HilbertStatement
open Set Filter
open scoped Topology
namespace HilbertNearZeroGeometry
set_option maxHeartbeats 1500000

noncomputable def cell (x:ℝ):ℤ:=⌊x/Real.pi⌋
noncomputable def center (k:ℤ):ℝ:=Real.pi*((k:ℝ)+1/2)

theorem cell_bounds (x:ℝ):Real.pi*(cell x:ℝ)≤x ∧ x<Real.pi*((cell x:ℝ)+1):=by
  have H1:=Int.floor_le (x/Real.pi)
  have H2:=Int.lt_floor_add_one (x/Real.pi)
  unfold cell
  constructor
  · have H: (⌊x/Real.pi⌋:ℝ)*Real.pi≤x:=(le_div_iff₀ Real.pi_pos).mp H1
    linarith
  · have H:x<((⌊x/Real.pi⌋:ℝ)+1)*Real.pi:=(div_lt_iff₀ Real.pi_pos).mp H2
    linarith

theorem cosine_distance (x:ℝ):|x-center (cell x)|≤(Real.pi/2)*|Real.cos x|:=by
  let r:=x-center (cell x)
  obtain ⟨HL,HU⟩:=cell_bounds x
  have hR:|r|≤Real.pi/2:=by
    rw [abs_le]
    dsimp [r,center]
    constructor <;> linarith
  have E:|Real.cos x|=|Real.sin r|:=by
    have H:x=(r+Real.pi/2)+(cell x:ℝ)*Real.pi:=by dsimp [r,center];ring
    conv_lhs=>rw [H,Real.cos_add_int_mul_pi,Real.cos_add_pi_div_two]
    rw [abs_mul,abs_neg,← Real.norm_eq_abs, norm_zpow,Real.norm_eq_abs,abs_neg,abs_one,one_zpow,one_mul]
  have Hz:2/Real.pi*|r|≤Real.sin |r|:=Real.mul_le_sin (abs_nonneg _) hR
  have H:Real.sin |r|=|Real.sin r|:=by
    by_cases h:0≤r
    · rw [abs_of_nonneg h,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith [le_abs_self r,Real.pi_pos]))]
    · rw [abs_of_neg (lt_of_not_ge h),Real.sin_neg,abs_of_nonpos (Real.sin_nonpos_of_nonpos_of_neg_pi_le (le_of_not_ge h) (by linarith [neg_abs_le r,Real.pi_pos]))]
  rw [H,← E] at Hz
  have Hz2 := (le_div_iff₀ (show 0<2/Real.pi by positivity)).2 (by simpa only [mul_comm] using Hz)
  exact Hz2.trans_eq (by field_simp [Real.pi_ne_zero])

theorem log_separation (x y:ℝ) (hx:0<x) (hxy:x≤y):
    y-x≤y*(Real.log y-Real.log x):=by
  have hy:0<y:=hx.trans_le hxy
  have H:=Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at H
  have H': y*(Real.log x-Real.log y)≤y*(x/y-1):=mul_le_mul_of_nonneg_left H hy.le
  have E:y*(x/y-1)=x-y:=by field_simp [hy.ne']
  rw [E] at H'
  linarith

theorem same_cell_distance (a θ M K x y:ℝ) (ha:0<a) (hM:0<M) (hK:0≤K)
    (hx:M≤x) (hy:y≤2*M) (hxy:x≤y)
    (Hx:|Real.cos (a*Real.log x+θ)|≤K/M)
    (Hy:|Real.cos (a*Real.log y+θ)|≤K/M)
    (hc:cell (a*Real.log x+θ)=cell (a*Real.log y+θ)):
    y-x≤2*Real.pi*K/a:=by
  have H1:|a*Real.log x+θ-center (cell (a*Real.log x+θ))|≤(Real.pi/2)*(K/M):=
    (cosine_distance _).trans (mul_le_mul_of_nonneg_left Hx (by positivity))
  have H2:|a*Real.log y+θ-center (cell (a*Real.log x+θ))|≤(Real.pi/2)*(K/M):=by
    rw [hc];exact (cosine_distance _).trans (mul_le_mul_of_nonneg_left Hy (by positivity))
  have H3:a*(Real.log y-Real.log x)≤Real.pi*K/M:=by
    obtain ⟨h1,h2⟩:=abs_le.mp H1
    obtain ⟨h3,h4⟩:=abs_le.mp H2
    nlinarith only [h4,h1, show Real.pi / 2 * (K/M) + Real.pi / 2 * (K/M) = Real.pi*K/M by ring]
  have hl:Real.log x≤Real.log y:=Real.log_le_log (hM.trans_le hx) hxy
  calc
    y-x≤y*(Real.log y-Real.log x):=log_separation x y (hM.trans_le hx) hxy
    _ ≤ 2*M*(Real.log y-Real.log x):=mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr hl)
    _ ≤ 2*M*(Real.pi*K/M/a):=mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mpr (by linarith [H3])) (by positivity)
    _ = _:=by field_simp [hM.ne',ha.ne']

#print axioms cell_bounds
#print axioms cosine_distance
#print axioms log_separation
#print axioms same_cell_distance
end HilbertNearZeroGeometry
