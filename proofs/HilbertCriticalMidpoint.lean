import HilbertCriticalKernel
import HilbertKernelMidpointSum
open Filter Set Complex MeasureTheory
open scoped Topology Interval ENNReal ComplexConjugate InnerProductSpace
namespace HilbertCriticalMidpoint
open HilbertKernelRegularity HilbertLogCellPartition HilbertMidpointGeometry HilbertKernelCellBounds HilbertKernelMidpointOff HilbertKernelMidpointDiag HilbertMidpointSum HilbertQuadratureProduct HilbertMidpointLocalError HilbertKernelMidpointSum HilbertCriticalKernel
set_option maxHeartbeats 1500000
theorem kernel_abs_plus_crit (x : ℝ)  :
    kernel 0 x=plus 0 |x| := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h,kernel_plus 0 x h]
  · rw [abs_of_nonpos h,← kernel_plus 0 (-x) (by linarith),kernel_even_crit x]


theorem off_error_crit (η C D : ℝ)  (hη : 0≤η) (hC : 0≤C) (hD : 0≤D)
    (K : ∀ x≥0,|plus 0 x|≤C*Real.exp (-η*x) ∧
      |deriv (plus 0) x|≤C*Real.exp (-η*x) ∧
      |deriv (deriv (plus 0)) x|≤C*Real.exp (-η*x))
    (u u1 u2 : ℝ→ℝ)
    (U : ∀ x≥0,|u x|≤D*Real.exp (-η*x) ∧ |u1 x|≤D*Real.exp (-η*x) ∧ |u2 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (Hu1 : ∀ x≥0,HasDerivWithinAt u1 (u2 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) (i j : ℕ) (hij : i≠j) :
    |(∫ z:ℝ in lo N (X N j)..hi N (X N j),kernel 0 (t N i-z)*u z)-
      kernel 0 (t N i-t N j)*u (t N j)/X N j|≤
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
  let f:=fun z:ℝ=>plus 0 (s*(z-t N i))
  let f1:=fun z:ℝ=>s*deriv (plus 0) (s*(z-t N i))
  let f2:=fun z:ℝ=>deriv (deriv (plus 0)) (s*(z-t N i))
  have P := affine_plus 0 (t N i) s hs
  have EQ (z:ℝ) (hz:z∈S) : f z=kernel 0 (t N i-z) := by
    dsimp [f];rw [E z hz,kernel_abs_plus_crit _]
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
    ∫ z:ℝ in lo N (X N j)..hi N (X N j),kernel 0 (t N i-z)*u z := by
    apply intervalIntegral.integral_congr
    intro z hz
    rw [uIcc_of_le (hc.1.trans hc.2)] at hz
    change f z*u z=kernel 0 (t N i-z)*u z
    rw [EQ z hz]
  change |(∫ z:ℝ in lo N (X N j)..hi N (X N j), f z*u z)-f c*u c/X N j|≤13*A*B/(X N j)^3 at HE
  rw [HI,EQ c hc] at HE
  refine HE.trans_eq ?_
  dsimp [A,B]
  rw [show 2*η=η+η by ring,Real.exp_add]
  rw [show -η*(t N j+|t N i-t N j|)= -η*t N j + -η*|t N i-t N j| by ring,Real.exp_add]
  ring


theorem diag_error_crit (η C D : ℝ)  (hη : 0≤η) (hC : 0≤C) (hD : 0≤D)
    (K : ∀ x≥0,|plus 0 x|≤C*Real.exp (-η*x) ∧
      |deriv (plus 0) x|≤C*Real.exp (-η*x) ∧
      |deriv (deriv (plus 0)) x|≤C*Real.exp (-η*x))
    (u u1 : ℝ→ℝ) (U : ∀ x≥0,|u x|≤D*Real.exp (-η*x) ∧ |u1 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) (j : ℕ) :
    |(∫ z:ℝ in lo N (X N j)..hi N (X N j),kernel 0 (t N j-z)*u z)-
      kernel 0 0*u (t N j)/X N j|≤
      (13*C*D*Real.exp (2*η))/(X N j)^2*Real.exp (-η*t N j) := by
  let S:=Icc (lo N (X N j)) (hi N (X N j))
  let c:=t N j
  have hp : 0<N := by linarith
  have hx : 1≤X N j := by unfold X;linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hxp : 0<X N j := by linarith
  have hc : c∈S := node_between N (X N j) hp hx
  let B:=D*Real.exp η*Real.exp (-η*c)
  have hB : 0≤B := by dsimp [B];positivity
  have Hdu (z:ℝ) (hz:z∈S) : HasDerivWithinAt u (u1 z) S z :=
    (Hu z (cell_nonneg N hN j hz)).mono (cell_nonneg N hN j)
  have HU (z:ℝ) (hz:z∈S) : |u z|≤B ∧ |u1 z|≤B := by
    have H:=U z (cell_nonneg N hN j hz)
    have E: D*Real.exp (-η*z)≤B := (mul_le_mul_of_nonneg_left (exp_cell N hN j j z η hη hz).1 hD).trans_eq (by dsimp [B,c];ring)
    exact ⟨H.1.trans E,H.2.trans E⟩
  have Udiff (z:ℝ) (hz:z∈S) : |u z-u c|≤B*|z-c| := by
    simpa only [Real.norm_eq_abs] using (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le Hdu
      (fun x hx=>by rw [Real.norm_eq_abs];exact (HU x hx).2) hc hz
  have HK (x:ℝ) (hx:0≤x) : |deriv (plus 0) x|≤C := (K x hx).2.1.trans
    (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
  have Kdiff (z:ℝ) : |kernel 0 (c-z)-kernel 0 0|≤C*|z-c| := by
    rw [kernel_abs_plus_crit _,kernel_plus 0 0 le_rfl]
    have H := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=plus 0) (f':=deriv (plus 0))
      (fun x _=>(((plus_smooth 0 2).differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt))
      (fun x hx=>by rw [Real.norm_eq_abs];exact HK x hx)
      (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl) (show |c-z|∈Ici 0 from mem_Ici.mpr (abs_nonneg _))
    simpa only [Real.norm_eq_abs,sub_zero,abs_abs,abs_sub_comm c z] using H
  have K0 : |kernel 0 0|≤C := by rw [kernel_plus 0 0 le_rfl];simpa using (K 0 le_rfl).1
  let f:=fun z:ℝ=>kernel 0 (c-z)*u z
  let v:=kernel 0 0*u c
  have Hv : |v|≤C*B := by dsimp [v];rw [abs_mul];exact mul_le_mul K0 (HU c hc).1 (abs_nonneg _) hC
  have Hcont : ContinuousOn f S := ((kernel_continuous 0).comp (by fun_prop)).continuousOn.mul (fun z hz=>(Hdu z hz).continuousWithinAt)
  have Hlip (z:ℝ) (hz:z∈S) : |f z-v|≤2*C*B*|z-c| := by
    have E : f z-v=(kernel 0 (c-z)-kernel 0 0)*u z+kernel 0 0*(u z-u c) := by dsimp [f,v];ring
    rw [E]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    calc
      _ ≤ (C*|z-c|)*B+C*(B*|z-c|) := add_le_add
        (mul_le_mul (Kdiff z) (HU z hz).1 (abs_nonneg _) (by positivity))
        (mul_le_mul K0 (Udiff z hz) (abs_nonneg _) hC)
      _ = _ := by ring
  have HE := cusp_cell_error N (X N j) v (2*C*B) hp hx (by positivity) f Hcont Hlip
  refine HE.trans ?_
  have Hpow : 1/(X N j)^3≤1/(X N j)^2 := one_div_le_one_div_of_le (by positivity) (by rw [pow_succ]; exact le_mul_of_one_le_right (sq_nonneg _) hx)
  calc
    _ ≤ (C*B)/(X N j)^3+2*(2*C*B)/(X N j)^2 := add_le_add_right (div_le_div_of_nonneg_right Hv (by positivity)) _
    _ ≤ 5*C*B/(X N j)^2 := by
      have H := mul_le_mul_of_nonneg_left Hpow (show 0≤C*B by positivity)
      rw [div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
      simp only [one_div] at H
      linarith
    _ ≤ _ := by
      have Hexp : Real.exp η≤Real.exp (2*η) := Real.exp_le_exp.mpr (by linarith)
      dsimp [B,c]
      calc
        _ ≤ 5*C*(D*Real.exp (2*η)*Real.exp (-η*t N j))/(X N j)^2 := by gcongr
        _ ≤ _ := by
          have h : 5*C*(D*Real.exp (2*η)*Real.exp (-η*t N j))/(X N j)^2 ≤ 13*C*(D*Real.exp (2*η)*Real.exp (-η*t N j))/(X N j)^2 := by gcongr <;> norm_num
          exact h.trans_eq (by ring)


theorem quad_sum_crit (η C D : ℝ)  (hη : 0<η) (hC : 0≤C) (hD : 0≤D)
    (K : ∀ x≥0,|plus 0 x|≤C*Real.exp (-η*x) ∧
      |deriv (plus 0) x|≤C*Real.exp (-η*x) ∧
      |deriv (deriv (plus 0)) x|≤C*Real.exp (-η*x))
    (u u1 u2 : ℝ→ℝ)
    (U : ∀ x≥0,|u x|≤D*Real.exp (-η*x) ∧ |u1 x|≤D*Real.exp (-η*x) ∧ |u2 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (Hu1 : ∀ x≥0,HasDerivWithinAt u1 (u2 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) (i : ℕ) :
    Summable (fun j:ℕ=>kernel 0 (t N i-t N j)*u (t N j)/X N j) ∧
    |(∫ z in Ioi (0:ℝ), kernel 0 (t N i-z)*u z)-
       ∑' j:ℕ,kernel 0 (t N i-t N j)*u (t N j)/X N j|≤
       5*(13*C*D*Real.exp (2*η))/N^2*Real.exp (-η*t N i) := by
  let A:=13*C*D*Real.exp (2*η)
  have hA : 0≤A := by dsimp [A];positivity
  let f:=fun z:ℝ=>kernel 0 (t N i-z)*u z
  let b:=fun j:ℕ=>∫ z:ℝ in lo N (X N j)..hi N (X N j),f z
  let v:=fun j:ℕ=>kernel 0 (t N i-t N j)*u (t N j)/X N j
  let e:=fun j:ℕ=>b j-v j
  have hF : IntegrableOn f (Ioi 0) := by
    have Hcont : ContinuousOn f (Ici 0) := ((kernel_continuous 0).comp (by fun_prop)).continuousOn.mul
      (fun x hx=>(Hu x hx).continuousWithinAt)
    have H := ((LogFourierKernel.exp_abs_integrable η hη).const_mul (C*D)).integrableOn (s:=Ioi (0:ℝ))
    apply H.mono' ((Hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz
    have hz' : 0≤z := hz.le
    have HK := (K |t N i-z| (abs_nonneg _)).1
    rw [← kernel_abs_plus_crit _] at HK
    have HK' := HK.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t N i-z)])))
    rw [Real.norm_eq_abs,show f z=kernel 0 (t N i-z)*u z by rfl,abs_mul,abs_of_nonneg hz']
    exact (mul_le_mul HK' (U z hz').1 (abs_nonneg _) hC).trans_eq (by ring)
  have Hsum := error_sum N hN i A η hA hη.le e
    (fun j hj=>off_error_crit η C D hη.le hC hD K u u1 u2 U Hu Hu1 N hN i j (Ne.symm hj))
    (by dsimp [e,b,v,f,A];rw [sub_self];exact diag_error_crit η C D hη.le hC hD K u u1 (fun x hx=>⟨(U x hx).1,(U x hx).2.1⟩) Hu N hN i)
  have hp : 0<N := by linarith
  have HF := hF
  rw [← cells_cover N hp] at HF
  have HB := hasSum_integral_iUnion (fun j:ℕ => measurableSet_Ioc (a:=edge N j) (b:=edge N (j+1))) (cells_disjoint N hp) HF
  have HBs : Summable b := by
    apply HB.summable.congr
    intro j
    dsimp [b]
    rw [edge_lo,edge_hi,intervalIntegral.integral_of_le ((edge_strict N hp).monotone (Nat.le_succ j))]
  have HV : Summable v := by
    apply (HBs.sub Hsum.1).congr
    intro j
    dsimp [e]
    ring
  refine ⟨HV,?_⟩
  have HI := integral_cells N hp f hF
  have HE : (∑' j,e j)=(∑' j,b j)-∑' j,v j := HBs.tsum_sub HV
  change |(∫ z in Ioi (0:ℝ),f z)-∑' j,v j|≤_
  rw [HI,← HE]
  exact Hsum.2

#print axioms kernel_abs_plus_crit
#print axioms off_error_crit
#print axioms diag_error_crit
#print axioms quad_sum_crit
end HilbertCriticalMidpoint
