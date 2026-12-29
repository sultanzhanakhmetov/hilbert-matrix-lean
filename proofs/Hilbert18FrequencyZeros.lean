import Hilbert18RootCountProduct
open Filter Set Finset
open scoped Topology
namespace Hilbert18FrequencyZeros
open Hilbert18RootCountProduct Hilbert18SortedSpectrum Hilbert18RelativeThreshold Hilbert18Statement Hilbert18SinhProduct HilbertStatement HilbertTailFinal
set_option maxHeartbeats 1500000

theorem U_zero_freq (α:ℝ) (n:ℕ) (ha:1/2≤α) (hN:0<anchor α n) (i:Fin (Fintype.card (Fin n))):
    U α n (freqAt α n i)=0 := by
  unfold U
  rw [sorted_det_product]
  have hh:=sorted_bounds n α ha i
  have H:=cosh_freq _ hh.1 hh.2
  change Real.cosh (Real.pi*freqAt α n i)=Real.pi/Hilbert18Statement.lambda n α i at H
  have Hzero:1-(Real.cosh (Real.pi*freqAt α n i)/Real.pi)*Hilbert18Statement.lambda n α i=0 := by
    rw [H]
    field_simp [Real.pi_ne_zero,hh.1.ne'] <;> ring
  rw [Finset.prod_eq_zero (mem_univ i) Hzero,mul_zero]

theorem U_zero_iff_freq (α:ℝ) (n:ℕ) (ha:1/2≤α) (hN:0<anchor α n) (a:ℝ) (ha0:0<a):
    U α n a=0 ↔ ∃ i:Fin (Fintype.card (Fin n)),freqAt α n i=a := by
  constructor
  · intro H
    unfold U at H
    have hscale:Hilbert18CosineUniform.scale α a≠0:=by unfold Hilbert18CosineUniform.scale;split_ifs <;> positivity
    have hp:((anchor α n)^(-exponent a))≠0:=(Real.rpow_pos_of_pos hN _).ne'
    have Hd:detHilbert n α (Real.cosh (Real.pi*a))=0 := (mul_eq_zero.mp H).resolve_left (mul_ne_zero hscale hp)
    rw [sorted_det_product] at Hd
    obtain ⟨i,hi,H⟩:=Finset.prod_eq_zero_iff.mp Hd
    have hh:=sorted_bounds n α ha i
    have Hc:Real.cosh (Real.pi*a)=Real.pi/Hilbert18Statement.lambda n α i := by
      apply (eq_div_iff hh.1.ne').mpr
      have E:(Real.cosh (Real.pi*a)/Real.pi)*Hilbert18Statement.lambda n α i=1:=by linarith
      calc
        _ = ((Real.cosh (Real.pi*a)/Real.pi)*Hilbert18Statement.lambda n α i)*Real.pi:=by field_simp [Real.pi_ne_zero]
        _ = _:=by rw [E,one_mul]
    have Hf:=cosh_freq _ hh.1 hh.2
    have he:Real.cosh (Real.pi*freqAt α n i)=Real.cosh (Real.pi*a):=Hf.trans Hc.symm
    have hf:=freqAt_pos α n ha i
    have h1:Real.pi*freqAt α n i≤Real.pi*a:=by
      have H:=he.le
      rw [Real.cosh_le_cosh,abs_of_pos (mul_pos Real.pi_pos hf),abs_of_pos (mul_pos Real.pi_pos ha0)] at H
      exact H
    have h2:Real.pi*a≤Real.pi*freqAt α n i:=by
      have H:=he.ge
      rw [Real.cosh_le_cosh,abs_of_pos (mul_pos Real.pi_pos ha0),abs_of_pos (mul_pos Real.pi_pos hf)] at H
      exact H
    exact ⟨i,mul_left_cancel₀ Real.pi_ne_zero (le_antisymm h1 h2)⟩
  · rintro ⟨i,rfl⟩
    exact U_zero_freq α n ha hN i

#print axioms U_zero_freq
#print axioms U_zero_iff_freq
end Hilbert18FrequencyZeros
