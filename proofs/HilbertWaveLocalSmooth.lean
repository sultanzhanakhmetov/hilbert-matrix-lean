import HilbertComplexError
open Filter Set Complex
open scoped Topology Matrix.Norms.Operator NNReal
namespace HilbertWaveLocalSmooth
open HilbertComplexError HilbertGrowingFrequency HilbertExactTransfer
set_option maxHeartbeats 1000000

theorem local_error_smooth (b σ a : ℝ) (hP : ContDiffAt ℝ 5 (P b σ 0) a) :
    ContDiffAt ℝ 5 (error b σ) a := by
  have HH : ContDiffAt ℝ 5 (P b σ 0-1) a := hP.sub contDiffAt_const
  exact ((complexEntry 0 0).contDiff.contDiffAt.comp a HH).add
    ((freqI_smooth a 5).mul ((complexEntry 0 1).contDiff.contDiffAt.comp a HH))

theorem error_smooth_eventually (σ : ℝ) :
    ∀ᶠ b : ℝ in atTop,∀ a:ℝ, |a|<3*b^(1/8:ℝ)→ContDiffAt ℝ 5 (error b σ) a := by
  obtain ⟨C,hC,H⟩ := growing_products σ
  filter_upwards [H] with b hb a ha
  have hx : a∈Ioo (-(3*b^(1/8:ℝ))) (3*b^(1/8:ℝ)) := abs_lt.mp ha
  exact local_error_smooth b σ a ((hb.1 0).contDiffAt (isOpen_Ioo.mem_nhds hx))

theorem error_smooth_index (α : ℝ) :
    ∀ᶠ j : ℕ in atTop,∀ x:ℝ, |x|<3*((j:ℝ)+α/2)^(1/8:ℝ)→
      ContDiffAt ℝ 5 (error ((j:ℝ)+α/2) ((α-1)/2)) x := by
  have HX : Tendsto (fun j:ℕ=>(j:ℝ)+α/2) atTop atTop :=
    (tendsto_atTop_add_const_right atTop (α/2) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  exact HX.eventually (error_smooth_eventually ((α-1)/2))

#print axioms local_error_smooth
#print axioms error_smooth_index
end HilbertWaveLocalSmooth
