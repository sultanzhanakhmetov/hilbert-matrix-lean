import Hilbert18EigenQuantization
open Filter Set
open scoped Topology
namespace UniformAudit
open Hilbert18EigenQuantization Hilbert18EigenLipschitz Hilbert18PhaseGrid Hilbert18GridCount Hilbert18PhaseRoots Hilbert18PhaseLabels Hilbert18RootCountProduct Hilbert18CosineRootControl Hilbert18FrequencyZeros Hilbert18Statement Hilbert18SortedSpectrum Hilbert18RelativeThreshold HilbertTailFinal HilbertPivotLogBounds
set_option maxHeartbeats 1500000

/-- The error constant is chosen before the upper endpoint. Uniqueness
    is for the phase equation alone. The lower cutoff in n may depend on a0. -/
theorem uniform_quantization (α A : ℝ) (ha : 1/2≤α) (hA : 0<A) :
    ∃ K>0, ∀ a0:ℝ, Real.pi*A<a0 → ∀ᶠ n:ℕ in atTop,
      let L:=Real.log (anchor α n)
      let m:=mCount α A n
      m≤Fintype.card (Fin n) ∧
      ∀ i:Fin (Fintype.card (Fin n)),i.val<m→
      (∀ j:Fin (Fintype.card (Fin n)),lambda n α j=lambda n α i→j=i) ∧
      ∃ u:ℝ,u∈Ioo 0 a0 ∧ phaseL α L u=Hilbert18PhaseLabels.center (i.val:ℤ) ∧
        (∀ v ∈ Ioo 0 a0, phaseL α L v=Hilbert18PhaseLabels.center (i.val:ℤ) → v=u) ∧
        |freqAt α n i-u|≤K/((anchor α n)^2*L) ∧
        |lambda n α i-eigen u|≤K*(i.val+1:ℝ)/((anchor α n)^2*L^2) := by
  let B := Real.pi*A+1
  have hb : Real.pi*A<B := by unfold B; linarith
  obtain ⟨K,hK,H⟩ := actual_eigen_quantization α A B ha hA hb
  refine ⟨K,hK,?_⟩
  intro a0 h0
  obtain ⟨T,hT,G⟩ := phase_grid_exists α A (max B a0) ha hA (hb.trans_le (le_max_left _ _))
  obtain ⟨S,hS,F⟩ := phase_grid_exists α A a0 ha hA h0
  have ht := Real.tendsto_log_atTop.comp (anchor_tendsto α)
  filter_upwards [H, ht.eventually_ge_atTop T, ht.eventually_ge_atTop S] with n hn h1 h2
  let L := Real.log (anchor α n)
  change T ≤ L at h1
  change S ≤ L at h2
  dsimp only at hn ⊢
  refine ⟨hn.1,?_⟩
  intro i hi
  obtain ⟨simple,u,⟨hu,he,err1,err2⟩,_⟩ := hn.2 i hi
  have hk : ((i.val+1:ℕ):ℝ) ≤ A*L :=
    (Nat.cast_le.mpr (show i.val+1 ≤ mCount α A n from hi)).trans
      (Nat.floor_le (mul_nonneg hA.le (hT.le.trans h1)))
  have eq : (((i.val+1:ℕ):ℝ)-1/2)*Real.pi = Hilbert18PhaseLabels.center (i.val:ℤ) := by
    unfold Hilbert18PhaseLabels.center; push_cast; ring
  have g := G L h1 _ (Nat.succ_pos i.val) hk
  have f := F L h2 _ (Nat.succ_pos i.val) hk
  rw [eq] at g f
  have uniq : ∀ v ∈ Ioo 0 a0, phaseL α L v=Hilbert18PhaseLabels.center (i.val:ℤ) → v=u := by
    intro v hv ev
    exact g.unique ⟨⟨hv.1,hv.2.trans_le (le_max_right _ _)⟩,ev⟩
      ⟨⟨hu.1,hu.2.trans_le (le_max_left _ _)⟩,he⟩
  obtain ⟨v,hv,ev⟩ := f.exists
  have huv := uniq v hv ev
  exact ⟨simple,u,huv ▸ hv,he,uniq,err1,err2⟩
#print axioms uniform_quantization
end UniformAudit
