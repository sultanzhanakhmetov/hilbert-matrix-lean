import HilbertReflectedFourier
import HilbertPolyExpIntegrable
open Filter Set Complex MeasureTheory
open scoped Topology
namespace HilbertReflectedTailPhase
open HilbertReflectedFourier HilbertPolyExpIntegrable HilbertReflectedPole
set_option maxHeartbeats 1000000

theorem reflected_phase_weight :
    ∃ C>0,∀ N X Y : ℝ, 1≤N→N≤X→N≤Y→
      (1+|Real.log X-Real.log Y|)^5*Real.exp (-(Real.log X+Real.log Y))≤C/N^2 := by
  obtain ⟨C,hC,H⟩ := major_bound 5 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro N X Y hn hx hy
  have hN : 0<N := by linarith
  have hX : 0<X := hN.trans_le hx
  have hY : 0<Y := hN.trans_le hy
  let d := Real.log X-Real.log Y
  let t := Real.log X+Real.log Y-2*Real.log N
  have HX := Real.log_le_log hN hx
  have HY := Real.log_le_log hN hy
  have Ht : 0≤t := by dsimp [t];linarith
  have Hd : |d|≤t := by apply abs_le.mpr; dsimp [d,t];constructor <;> linarith
  have HE : Real.exp (-(Real.log X+Real.log Y))=Real.exp (-t)/N^2 := by
    rw [show -(Real.log X+Real.log Y)= -t+(-2*Real.log N) by dsimp [t];ring,Real.exp_add]
    rw [show -2*Real.log N= -(Real.log N+Real.log N) by ring,Real.exp_neg (Real.log N+Real.log N),Real.exp_add,Real.exp_log hN]
    ring
  have HH := H t
  rw [major,abs_of_nonneg Ht,neg_one_mul] at HH
  have H1 : Real.exp (-(1/2)*t)≤1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have H2 : (1+t)^5*Real.exp (-t)≤C := HH.trans (by simpa using mul_le_mul_of_nonneg_left H1 hC.le)
  change (1+|d|)^5*Real.exp (-(Real.log X+Real.log Y))≤_
  rw [HE]
  calc
    _ ≤ (1+t)^5*(Real.exp (-t)/N^2) := by gcongr
    _ = ((1+t)^5*Real.exp (-t))/N^2 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right H2 (by positivity)

theorem reflected_phase_fourier (a b : ℝ) (hb : 0≤b) :
    ∃ C>0,∀ N X Y : ℝ, 1≤N→N≤X→N≤Y→
      (1+|Real.log X-Real.log Y|)^5*
       ‖∫ x:ℝ,osc (Real.log X+Real.log Y) x*reflected a b (x:ℂ)‖≤C/N^2 := by
  obtain ⟨C,hC,H⟩ := reflected_fourier_bound a b hb
  obtain ⟨D,hD,J⟩ := reflected_phase_weight
  refine ⟨C*D,by positivity,?_⟩
  intro N X Y hn hx hy
  have hT : 0≤Real.log X+Real.log Y := add_nonneg
    (Real.log_nonneg (hn.trans hx)) (Real.log_nonneg (hn.trans hy))
  have HH := H (Real.log X+Real.log Y) hT
  calc
    _ ≤ (1+|Real.log X-Real.log Y|)^5*(C*Real.exp (-(Real.log X+Real.log Y))) :=
      mul_le_mul_of_nonneg_left HH (by positivity)
    _ = C*((1+|Real.log X-Real.log Y|)^5*Real.exp (-(Real.log X+Real.log Y))) := by ring
    _ ≤ C*(D/N^2) := mul_le_mul_of_nonneg_left (J N X Y hn hx hy) hC.le
    _ = _ := by ring

#print axioms reflected_phase_weight
#print axioms reflected_phase_fourier
end HilbertReflectedTailPhase
