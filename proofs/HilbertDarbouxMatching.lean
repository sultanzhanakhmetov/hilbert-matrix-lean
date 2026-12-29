import HilbertLogPhaseDensity
import HilbertRecurrenceSpan

open Filter Set
open scoped Topology ComplexConjugate
namespace HilbertDarbouxMatching
open HilbertWaveFrequency HilbertLogPhaseDensity HilbertRecurrenceSpan
set_option maxHeartbeats 1000000

noncomputable def w (b : ℝ) (k : ℕ) : ℂ := (Real.sqrt (b+k):ℂ)
noncomputable def z (b a : ℝ) (k : ℕ) : ℂ := phase (Real.log (b+k)) a

theorem lin_asymptotic (b a : ℝ) (f : ℕ→ℂ) (c d : ℂ)
    (h : Tendsto (fun k => w b k*f k-z b a k) atTop (𝓝 0)) :
    Tendsto (fun k => w b k*(c*f k+d*conj (f k))-(c*z b a k+d*conj (z b a k))) atTop (𝓝 0) := by
  have Hc := Complex.continuous_conj.continuousAt.tendsto.comp h
  have H := (h.const_mul c).add (Hc.const_mul d)
  have E : (fun k => w b k*(c*f k+d*conj (f k))-(c*z b a k+d*conj (z b a k)))=
      (fun k => c*(w b k*f k-z b a k)+d*conj (w b k*f k-z b a k)) := by
    funext k
    simp [w,map_sub,map_mul]
    ring
  rw [E]
  simpa using H

theorem wave_independent (b a : ℝ) (hb : 0<b) (ha : 0<a) (f : ℕ→ℂ)
    (h : Tendsto (fun k => w b k*f k-z b a k) atTop (𝓝 0)) :
    ∀ c d : ℂ, (∀ k,c*f k+d*conj (f k)=0) → c=0 ∧ d=0 := by
  intro c d hEq
  have H := lin_asymptotic b a f c d h
  simp_rw [hEq,mul_zero,zero_sub] at H
  have H' := H.neg
  apply phase_coeff_unique b a hb ha
  simpa [z] using H'

theorem darboux_match (b a : ℝ) (hb : 0<b) (ha : 0<a) (r s f q : ℕ→ℂ) (B : ℂ)
    (hf : solves r s f) (hfc : solves r s (fun k=>conj (f k))) (hq : solves r s q)
    (h : Tendsto (fun k => w b k*f k-z b a k) atTop (𝓝 0))
    (hDarboux : Tendsto (fun k => w b k*q k-(B*z b a k+conj B*conj (z b a k))) atTop (𝓝 0)) :
    ∀ k, q k=B*f k+conj B*conj (f k) := by
  have hd := determinant_nonzero r s f (fun k => conj (f k)) hf hfc (wave_independent b a hb ha f h)
  obtain ⟨c,d,Hq⟩ := solves_span r s f (fun k => conj (f k)) q hf hfc hq hd
  have H := lin_asymptotic b a f c d h
  simp_rw [← Hq] at H
  have HH := hDarboux.sub H
  have E : (fun k => (w b k*q k-(B*z b a k+conj B*conj (z b a k)))-
          (w b k*q k-(c*z b a k+d*conj (z b a k))))=
        (fun k => (c-B)*z b a k+(d-conj B)*conj (z b a k)) := by funext k; ring
  rw [E,sub_zero] at HH
  have ⟨hc,hd⟩ := phase_coeff_unique b a hb ha (c-B) (d-conj B) HH
  simp only [sub_eq_zero] at hc hd
  simpa [hc,hd] using Hq

#print axioms wave_independent
#print axioms darboux_match
end HilbertDarbouxMatching
