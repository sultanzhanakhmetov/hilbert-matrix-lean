import HilbertKernelMidpointDiag
import HilbertMidpointSum
import HilbertPolyExpIntegrable
open Filter Set MeasureTheory
open scoped Topology Interval
namespace HilbertKernelMidpointSum
open HilbertKernelRegularity HilbertLogCellPartition HilbertMidpointGeometry HilbertKernelCellBounds HilbertKernelMidpointOff HilbertKernelMidpointDiag HilbertMidpointSum
set_option maxHeartbeats 1000000

theorem quad_sum (a η C D : ℝ) (ha : 0<a) (hη : 0<η) (hC : 0≤C) (hD : 0≤D)
    (K : ∀ x≥0,|plus a x|≤C*Real.exp (-η*x) ∧
      |deriv (plus a) x|≤C*Real.exp (-η*x) ∧
      |deriv (deriv (plus a)) x|≤C*Real.exp (-η*x))
    (u u1 u2 : ℝ→ℝ)
    (U : ∀ x≥0,|u x|≤D*Real.exp (-η*x) ∧ |u1 x|≤D*Real.exp (-η*x) ∧ |u2 x|≤D*Real.exp (-η*x))
    (Hu : ∀ x≥0,HasDerivWithinAt u (u1 x) (Ici 0) x)
    (Hu1 : ∀ x≥0,HasDerivWithinAt u1 (u2 x) (Ici 0) x)
    (N : ℝ) (hN : 1≤N) (i : ℕ) :
    Summable (fun j:ℕ=>kernel a (t N i-t N j)*u (t N j)/X N j) ∧
    |(∫ z in Ioi (0:ℝ), kernel a (t N i-z)*u z)-
       ∑' j:ℕ,kernel a (t N i-t N j)*u (t N j)/X N j|≤
       5*(13*C*D*Real.exp (2*η))/N^2*Real.exp (-η*t N i) := by
  let A:=13*C*D*Real.exp (2*η)
  have hA : 0≤A := by dsimp [A];positivity
  let f:=fun z:ℝ=>kernel a (t N i-z)*u z
  let b:=fun j:ℕ=>∫ z:ℝ in lo N (X N j)..hi N (X N j),f z
  let v:=fun j:ℕ=>kernel a (t N i-t N j)*u (t N j)/X N j
  let e:=fun j:ℕ=>b j-v j
  have hF : IntegrableOn f (Ioi 0) := by
    have Hcont : ContinuousOn f (Ici 0) := ((kernel_continuous a).comp (by fun_prop)).continuousOn.mul
      (fun x hx=>(Hu x hx).continuousWithinAt)
    have H := ((LogFourierKernel.exp_abs_integrable η hη).const_mul (C*D)).integrableOn (s:=Ioi (0:ℝ))
    apply H.mono' ((Hcont.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro z hz
    have hz' : 0≤z := hz.le
    have HK := (K |t N i-z| (abs_nonneg _)).1
    rw [← kernel_abs_plus a _ ha] at HK
    have HK' := HK.trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg (t N i-z)])))
    rw [Real.norm_eq_abs,show f z=kernel a (t N i-z)*u z by rfl,abs_mul,abs_of_nonneg hz']
    exact (mul_le_mul HK' (U z hz').1 (abs_nonneg _) hC).trans_eq (by ring)
  have Hsum := error_sum N hN i A η hA hη.le e
    (fun j hj=>off_error a η C D ha hη.le hC hD K u u1 u2 U Hu Hu1 N hN i j (Ne.symm hj))
    (by dsimp [e,b,v,f,A];rw [sub_self];exact diag_error a η C D ha hη.le hC hD K u u1 (fun x hx=>⟨(U x hx).1,(U x hx).2.1⟩) Hu N hN i)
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

#print axioms quad_sum
end HilbertKernelMidpointSum
