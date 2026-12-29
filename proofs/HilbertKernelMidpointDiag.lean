import HilbertKernelMidpointOff
open Filter Set
open scoped Topology Interval
namespace HilbertKernelMidpointDiag
open HilbertKernelRegularity HilbertLogCellPartition HilbertMidpointGeometry HilbertKernelCellBounds HilbertKernelMidpointOff HilbertMidpointLocalError
set_option maxHeartbeats 1000000

theorem diag_error (a η C D : ℝ) (ha : 0<a) (hη : 0≤η) (hC : 0≤C) (hD : 0≤D)
    (K : ∀ x≥0,|plus a x|≤C*Real.exp (-η*x) ∧
      |deriv (plus a) x|≤C*Real.exp (-η*x) ∧
      |deriv (deriv (plus a)) x|≤C*Real.exp (-η*x))
    (u u1 : ℝ→ℝ) (U : ∀ x≥0,|u x|≤D*Real.exp (-η*x) ∧ |u1 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) (j : ℕ) :
    |(∫ z:ℝ in lo N (X N j)..hi N (X N j),kernel a (t N j-z)*u z)-
      kernel a 0*u (t N j)/X N j|≤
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
  have HK (x:ℝ) (hx:0≤x) : |deriv (plus a) x|≤C := (K x hx).2.1.trans
    (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith)))
  have Kdiff (z:ℝ) : |kernel a (c-z)-kernel a 0|≤C*|z-c| := by
    rw [kernel_abs_plus a _ ha,kernel_plus a 0 le_rfl]
    have H := (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f:=plus a) (f':=deriv (plus a))
      (fun x _=>(((plus_smooth a 2).differentiable (by norm_num) x).hasDerivAt.hasDerivWithinAt))
      (fun x hx=>by rw [Real.norm_eq_abs];exact HK x hx)
      (show (0:ℝ)∈Ici 0 from mem_Ici.mpr le_rfl) (show |c-z|∈Ici 0 from mem_Ici.mpr (abs_nonneg _))
    simpa only [Real.norm_eq_abs,sub_zero,abs_abs,abs_sub_comm c z] using H
  have K0 : |kernel a 0|≤C := by rw [kernel_plus a 0 le_rfl];simpa using (K 0 le_rfl).1
  let f:=fun z:ℝ=>kernel a (c-z)*u z
  let v:=kernel a 0*u c
  have Hv : |v|≤C*B := by dsimp [v];rw [abs_mul];exact mul_le_mul K0 (HU c hc).1 (abs_nonneg _) hC
  have Hcont : ContinuousOn f S := ((kernel_continuous a).comp (by fun_prop)).continuousOn.mul (fun z hz=>(Hdu z hz).continuousWithinAt)
  have Hlip (z:ℝ) (hz:z∈S) : |f z-v|≤2*C*B*|z-c| := by
    have E : f z-v=(kernel a (c-z)-kernel a 0)*u z+kernel a 0*(u z-u c) := by dsimp [f,v];ring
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

#print axioms diag_error
end HilbertKernelMidpointDiag
