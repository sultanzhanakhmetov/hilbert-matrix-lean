import Hilbert18UniformLemma51
import Hilbert18UniformSquareInverse
import HilbertCriticalSquareLemma51
import HilbertSquareSource
import HilbertSpectralInverseInput
open Filter Set Complex MeasureTheory
open scoped Topology ENNReal ComplexConjugate InnerProductSpace
namespace Hilbert18UniformSpectralInput
open HilbertSpectralInput HilbertLemma51Threshold HilbertActualInverseWeight HilbertActualQuadrature HilbertActualTailOperator HilbertTailFinal HilbertLogCellPartition HilbertOperatorRow HilbertUnclippedWeight HilbertBoundedDiagonal HilbertReciprocalCoercivity LogEmbeddingHilbert HilbertCriticalSquareInverse HilbertCriticalSquareLemma51 HilbertSquareSource
set_option maxHeartbeats 1500000
open Hilbert18UniformLemma51 Hilbert18UniformSquareInverse
theorem spectral_square_inverse_input_uniform (Pmax α : ℝ) (hmax:0≤Pmax) (hα:1/2≤α) :
    ∃ (δ D C:ℝ) (n0:ℕ),0<δ ∧ 0<D ∧ 0<C ∧ ∀ a∈Icc 0 Pmax,∃ (uH:H) (q q1 q2:ℝ→ℝ),
      ⇑uH=ᵐ[volume]HilbertHalflineInput.ext spectralU ∧
      HilbertHalflineInput.ext q=ᵐ[volume]⇑(Ring.inverse (Khalf a α hα) uH) ∧
      (∀ t≥0,KuPoint a q t=spectralU t) ∧
      (∀ t≥0,HasDerivWithinAt q (q1 t) (Ici 0) t) ∧
      (∀ t≥0,HasDerivWithinAt q1 (q2 t) (Ici 0) t) ∧
      (∀ t≥0,|q t|≤D*Real.exp (-δ*t) ∧ |q1 t|≤D*Real.exp (-δ*t) ∧ |q2 t|≤D*Real.exp (-δ*t)) ∧
      ∀ n≥n0,1≤anchor α n →
        ∃ e:Seq,(∀ j,e j=(1+t (anchor α n) j)^2*(Ring.inverse (Ktail a α hα n) (source α hα n) j-sample (anchor α n) q j)) ∧
          ‖e‖≤C/(anchor α n)^2 := by
  let u1:=fun t:ℝ=> (-1/2:ℝ)*spectralU t
  let u2:=fun t:ℝ=> (1/4:ℝ)*spectralU t
  have U (t:ℝ) (ht:0≤t):|spectralU t|≤1*Real.exp (-(1/2:ℝ)*t) ∧ |u1 t|≤1*Real.exp (-(1/2:ℝ)*t) ∧ |u2 t|≤1*Real.exp (-(1/2:ℝ)*t) := by
    have E : spectralU t=Real.exp (-(1/2:ℝ)*t) := by unfold spectralU;congr 1;ring
    have hpos:0<spectralU t:=Real.exp_pos _
    rw [← E,one_mul,abs_of_pos hpos]
    refine ⟨le_rfl,?_,?_⟩
    · change |(-1/2:ℝ)*spectralU t|≤spectralU t
      rw [abs_mul,abs_of_pos hpos]
      norm_num
      linarith
    · change |(1/4:ℝ)*spectralU t|≤spectralU t
      rw [abs_mul,abs_of_pos hpos]
      norm_num
      linarith
  have D (t:ℝ):HasDerivAt spectralU (u1 t) t:=by
    unfold spectralU u1
    convert ((Real.hasDerivAt_exp (-t/2)).comp t (((hasDerivAt_id t).neg).div_const 2)) using 1 <;> unfold spectralU <;> ring
  have D1 (t:ℝ):HasDerivAt u1 (u2 t) t:=by
    convert (D t).const_mul (-1/2:ℝ) using 1
    unfold u1 u2
    ring
  obtain ⟨δ,Dq,C0,n0,hδ,_,hDq,hC0,H⟩:=inverse_square_lemma_threshold_uniform Pmax α (1/2) 1 hmax hα (by norm_num) (by norm_num)
  obtain ⟨C1,hC1,HS⟩:=square_weighted_source α hα
  obtain ⟨M,hM,HI⟩:=actual_square_inverse_uniform Pmax α hmax hα
  obtain ⟨n1,Hn1⟩:=eventually_atTop.mp HS
  refine ⟨δ,Dq,M*C1+C0,max n0 n1,hδ,hDq,by positivity,?_⟩
  intro a ha
  obtain ⟨uH,q,q1,q2,HE,HQ,Hpt,Hq,Hq1,Hqb,Hsample⟩:=H a ha spectralU u1 u2 U (fun t _=>(D t).hasDerivWithinAt) (fun t _=>(D1 t).hasDerivWithinAt)
  refine ⟨uH,q,q1,q2,HE,HQ,Hpt,Hq,Hq1,Hqb,?_⟩
  intro n hn hN
  have Hn:=Hn1 n ((le_max_right _ _).trans hn)
  have hn0:n0≤n:=(le_max_left _ _).trans hn
  let N:=anchor α n
  let T:=Ring.inverse (Ktail a α hα n)
  let w:=fun j:ℕ=>(1+t N j)^2
  have hw (j:ℕ):1≤w j:=by dsimp [w];nlinarith [node_nonneg N (by linarith) j]
  obtain ⟨x,y,f,hx,hy,hf,hfn⟩:=Hsample n hn0
  obtain ⟨e,he,hen⟩:=Hn hN
  obtain ⟨_,B,hB,HB⟩:=HI a ha n hN
  have Hinv : inverseWeight w hw e=source α hα n-y := by
    apply lp.ext
    funext j
    unfold inverseWeight
    rw [diagOp_apply,he,← hy,lp.coeFn_sub,Pi.sub_apply]
    have hp:0<w j:=by linarith [hw j]
    change (w j)⁻¹*(w j*(source α hα n j-y j))=_
    field_simp [hp.ne']
  let z:=B e+f
  refine ⟨z,?_,?_⟩
  · intro j
    unfold z
    rw [lp.coeFn_add,Pi.add_apply,HB,Hinv,map_sub,lp.coeFn_sub,Pi.sub_apply,hf,← hx]
    change w j*(T (source α hα n) j-T y j)+w j*(T y j-x j)=_
    ring
  · calc
      _ ≤ ‖B e‖+‖f‖:=norm_add_le _ _
      _ ≤ M*(C1/N^2)+C0/N^2:=add_le_add ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hB hen (norm_nonneg _) hM.le)) hfn
      _ = _:=by ring


#print axioms spectral_square_inverse_input_uniform
end Hilbert18UniformSpectralInput
