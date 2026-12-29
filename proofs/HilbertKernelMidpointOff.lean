import HilbertKernelCellBounds
open Filter Set
open scoped Topology Interval
namespace HilbertKernelMidpointOff
open HilbertKernelRegularity HilbertLogCellPartition HilbertMidpointGeometry HilbertQuadratureProduct HilbertKernelCellBounds
set_option maxHeartbeats 1000000

theorem cell_nonneg (N : ℝ) (hN : 1≤N) (j : ℕ) :
    Icc (lo N (X N j)) (hi N (X N j)) ⊆ Ici 0 := by
  intro z hz
  have hp : 0<N := by linarith
  have H := (edge_strict N hp).monotone (Nat.zero_le j)
  rw [edge_zero N hp,← edge_lo] at H
  exact H.trans hz.1

theorem off_error (a η C D : ℝ) (ha : 0<a) (hη : 0≤η) (hC : 0≤C) (hD : 0≤D)
    (K : ∀ x≥0,|plus a x|≤C*Real.exp (-η*x) ∧
      |deriv (plus a) x|≤C*Real.exp (-η*x) ∧
      |deriv (deriv (plus a)) x|≤C*Real.exp (-η*x))
    (u u1 u2 : ℝ→ℝ)
    (U : ∀ x≥0,|u x|≤D*Real.exp (-η*x) ∧ |u1 x|≤D*Real.exp (-η*x) ∧ |u2 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (Hu1 : ∀ x≥0,HasDerivWithinAt u1 (u2 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) (i j : ℕ) (hij : i≠j) :
    |(∫ z:ℝ in lo N (X N j)..hi N (X N j),kernel a (t N i-z)*u z)-
      kernel a (t N i-t N j)*u (t N j)/X N j|≤
      (13*C*D*Real.exp (2*η))/(X N j)^3*Real.exp (-η*(t N j+|t N i-t N j|)) := by
  let S:=Icc (lo N (X N j)) (hi N (X N j))
  let c:=t N j
  have hp : 0<N := by linarith
  have hx : 1≤X N j := by unfold X;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hc : c∈S := node_between N (X N j) hp hx
  let s:ℝ:=if i<j then 1 else -1
  have hs : |s|=1 := by dsimp [s];split <;> norm_num
  have E (z:ℝ) (hz:z∈S) : s*(z-t N i)=|t N i-z| := by
    have H := off_cell N hN i j z hz
    rcases lt_or_gt_of_ne hij with h|h
    · simp only [s,if_pos h,one_mul,abs_of_nonpos (sub_nonpos.mpr (H.2 h))]
      ring
    · simp only [s,if_neg (not_lt_of_ge h.le),neg_mul,one_mul,abs_of_nonneg (sub_nonneg.mpr (H.1 h))]
      ring
  let f:=fun z:ℝ=>plus a (s*(z-t N i))
  let f1:=fun z:ℝ=>s*deriv (plus a) (s*(z-t N i))
  let f2:=fun z:ℝ=>deriv (deriv (plus a)) (s*(z-t N i))
  have P := affine_plus a (t N i) s hs
  have EQ (z:ℝ) (hz:z∈S) : f z=kernel a (t N i-z) := by
    dsimp [f];rw [E z hz,kernel_abs_plus a _ ha]
  let A:=C*Real.exp η*Real.exp (-η*|t N i-t N j|)
  let B:=D*Real.exp η*Real.exp (-η*t N j)
  have hA : 0≤A := by dsimp [A];positivity
  have hB : 0≤B := by dsimp [B];positivity
  have Hf (z:ℝ) (hz:z∈S) : |f z|≤A ∧ |f1 z|≤A ∧ |f2 z|≤A := by
    have EK := E z hz
    have HK := K (s*(z-t N i)) (by rw [EK];positivity)
    have Hb := (exp_cell N hN i j z η hη hz).2
    dsimp [f,f1,f2,A]
    rw [abs_mul,hs,one_mul]
    rw [EK] at HK ⊢
    exact ⟨HK.1.trans ((mul_le_mul_of_nonneg_left Hb hC).trans_eq (by ring)),
      HK.2.1.trans ((mul_le_mul_of_nonneg_left Hb hC).trans_eq (by ring)),
      HK.2.2.trans ((mul_le_mul_of_nonneg_left Hb hC).trans_eq (by ring))⟩
  have Hg (z:ℝ) (hz:z∈S) : |u z|≤B ∧ |u1 z|≤B ∧ |u2 z|≤B := by
    have HU := U z (cell_nonneg N hN j hz)
    have HB : D*Real.exp (-η*z)≤B := (mul_le_mul_of_nonneg_left (exp_cell N hN i j z η hη hz).1 hD).trans_eq (by dsimp [B];ring)
    exact ⟨HU.1.trans HB,HU.2.1.trans HB,HU.2.2.trans HB⟩
  have HE := product_error N (X N j) A B hp hx hA hB f f1 f2 u u1 u2
    (fun z _=>(P.1 z).hasDerivWithinAt) (fun z _=>(P.2 z).hasDerivWithinAt)
    (fun z hz=>(Hu z (cell_nonneg N hN j hz)).mono (cell_nonneg N hN j))
    (fun z hz=>(Hu1 z (cell_nonneg N hN j hz)).mono (cell_nonneg N hN j)) Hf Hg
  have HI : (∫ z:ℝ in lo N (X N j)..hi N (X N j),f z*u z)=
    ∫ z:ℝ in lo N (X N j)..hi N (X N j),kernel a (t N i-z)*u z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (hc.1.trans hc.2)] at hz
    change f z*u z=kernel a (t N i-z)*u z
    rw [EQ z hz]
  change |(∫ z:ℝ in lo N (X N j)..hi N (X N j), f z*u z)-f c*u c/X N j|≤13*A*B/(X N j)^3 at HE
  rw [HI,EQ c hc] at HE
  refine HE.trans_eq ?_
  dsimp [A,B]
  rw [show 2*η=η+η by ring,Real.exp_add]
  rw [show -η*(t N j+|t N i-t N j|)= -η*t N j + -η*|t N i-t N j| by ring,Real.exp_add]
  ring

#print axioms off_error
end HilbertKernelMidpointOff
