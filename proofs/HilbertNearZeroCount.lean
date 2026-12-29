import HilbertNearZeroBound
open Finset Filter
open scoped Topology
namespace HilbertNearZeroCount
open HilbertNearZeroGeometry HilbertNearZeroBound HilbertStatement
set_option maxHeartbeats 1600000
noncomputable def nearSet (α β B:ℝ) (T:ℕ):Finset ℕ:=by
  classical
  exact (Icc 1 T).filter (fun n=>|detHilbert n α β|≤B*((n:ℝ)+(α-1)/2)^(exponent (frequency β)-1))

theorem count_large (α β B:ℝ) (hα:1/2≤α) (hβ:1<β) (hB:0≤B):
  ∃ M:ℕ, ∃ C≥0,∀ T:ℕ, M≤T →
    ((nearSet α β B T).filter (fun n=>M≤n)).card ≤ C*Real.log (2*(T:ℝ)) :=by
  classical
  obtain ⟨K,hK,M0,HM⟩:=small_cos α β B hα hβ hB
  let M:=max M0 2
  let a:=frequency β
  let θ:=theta α a β
  let s:=(α-1)/2
  let N:=fun n:ℕ=>(n:ℝ)+s
  let k:=fun n:ℕ=>cell (a*Real.log (N n)+θ)
  let D:=Real.exp (Real.pi/a)*Real.pi*K/a
  let L:=⌈D⌉₊+1
  have ha:0<a:=frequency_pos hβ
  have hD:0≤D:=by dsimp [D];positivity
  have hL:0<L:=by dsimp [L];omega
  have hDL:D<(L:ℝ):=by
    dsimp [L];push_cast;linarith [Nat.le_ceil D]
  have hN (n:ℕ) (hn:M≤n):1≤N n:=(HM n (by dsimp [M] at hn;omega)).1
  have hmono (n m:ℕ) (hn:M≤n) (hnm:n≤m):k n≤k m:=by
    unfold k cell
    apply Int.floor_le_floor
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ha.le
    exact Real.log_le_log (by linarith [hN n hn]) (by dsimp [N];exact add_le_add_right (by exact_mod_cast hnm) _)
  let U:=max 1 (1+|s|)
  have hU:1≤U:=le_max_left _ _
  let C0:=a/Real.pi*(1+Real.log U/Real.log 2)+2/Real.log 2
  have hC0:0≤C0:=by
    dsimp [C0]
    have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
    have hlogU:0≤Real.log U:=Real.log_nonneg hU
    positivity
  refine ⟨M,(L:ℝ)*C0,by positivity,?_⟩
  intro T hT
  let S:=(nearSet α β B T).filter (fun n=>M≤n)
  have hmem (n:ℕ) (hn:n∈S): M≤n ∧ n≤T ∧
      |Real.cos (a*Real.log (N n)+θ)|≤K/N n:=by
    simp only [S,nearSet,mem_filter,mem_Icc] at hn
    exact ⟨hn.2,hn.1.1.2,(HM n (by dsimp [M] at hn;omega)).2 hn.1.2⟩
  have Hcard:S.card≤((Icc (k M) (k T)).product (range L)).card:=by
    apply card_le_card_of_injOn (fun n:ℕ=>(k n,n%L))
    · intro n hn
      obtain ⟨h1,h2,_⟩:=hmem n hn
      exact mem_product.mpr ⟨mem_Icc.mpr ⟨hmono M n le_rfl h1,hmono n T h1 h2⟩,mem_range.mpr (Nat.mod_lt _ hL)⟩
    · intro n hn m hm H
      have hc:k n=k m:=congrArg Prod.fst H
      have hmod:n%L=m%L:=congrArg Prod.snd H
      have hdiam (i j:ℕ) (hi:i∈S) (hj:j∈S) (hij:i≤j) (hc:k i=k j):
          (j:ℝ)-(i:ℝ)≤D:=by
        obtain ⟨hi0,_,Hi⟩:=hmem i hi
        obtain ⟨hj0,_,Hj⟩:=hmem j hj
        have H:=global_cell_diameter a θ K (N i) (N j) ha (by linarith [hN i hi0])
          (by dsimp [N];exact add_le_add_right (by exact_mod_cast hij) _) hK Hi Hj hc
        dsimp [N,D] at H ⊢
        linarith
      apply Nat.ModEq.eq_of_abs_lt hmod
      rw [abs_lt]
      constructor
      · have H1: (n:ℝ)-(m:ℝ)<(L:ℝ):=by
          by_cases h:m≤n
          · exact (hdiam m n hm hn h hc.symm).trans_lt hDL
          · have H:(n:ℝ)≤m:=by exact_mod_cast (show n≤m by omega)
            linarith [show 0<(L:ℝ) by exact_mod_cast hL]
        have : -((L:ℤ)) < (m:ℤ)-(n:ℤ) := by exact_mod_cast (show -(L:ℝ)<(m:ℝ)-(n:ℝ) by linarith)
        exact this
      · have H1: (m:ℝ)-(n:ℝ)<(L:ℝ):=by
          by_cases h:n≤m
          · exact (hdiam n m hn hm h hc).trans_lt hDL
          · have H:(m:ℝ)≤n:=by exact_mod_cast (show m≤n by omega)
            linarith [show 0<(L:ℝ) by exact_mod_cast hL]
        exact_mod_cast H1
  have hcell:k M≤k T:=hmono M T le_rfl hT
  have hcardZ:((Icc (k M) (k T)).card:ℤ)=k T+1-k M:=Int.card_Icc_of_le (k M) (k T) (by omega)
  have Hfloor: ((k T:ℤ):ℝ)+1-(k M:ℝ) ≤ a/Real.pi*Real.log (N T)+2:=by
    have h1:=cell_bounds (a*Real.log (N M)+θ)
    have h2:=cell_bounds (a*Real.log (N T)+θ)
    have hl:0≤Real.log (N M):=Real.log_nonneg (hN M le_rfl)
    have H1: θ/Real.pi-1≤(k M:ℝ):=by
      have HH: θ/Real.pi ≤ (k M:ℝ)+1 := by
        apply (div_le_iff₀ Real.pi_pos).mpr
        change Real.pi * (k M:ℝ) ≤ a*Real.log (N M)+θ ∧ a*Real.log (N M)+θ <Real.pi*((k M:ℝ)+1) at h1
        nlinarith only [h1.2,mul_nonneg ha.le hl]
      nlinarith
    have H2:(k T:ℝ)≤(a*Real.log (N T)+θ)/Real.pi:=(le_div_iff₀ Real.pi_pos).mpr (by simpa [k,mul_comm] using h2.1)
    calc
      _ ≤ (a*Real.log (N T)+θ)/Real.pi+1-(θ/Real.pi-1):=by linarith
      _ = _:=by ring
  have hT1:1≤(T:ℝ):=by exact_mod_cast (show 1≤T by dsimp [M] at hT;omega)
  have hTp:0<(T:ℝ):=by linarith
  have hUp:0<U:=by linarith
  have hNT:N T≤(T:ℝ)*U:=by
    dsimp [N]
    have h:=le_max_right (1:ℝ) (1+|s|)
    nlinarith [le_abs_self s,mul_nonneg (sub_nonneg.mpr hT1) (sub_nonneg.mpr hU),mul_le_mul_of_nonneg_left h hTp.le]
  have Hlog:Real.log (N T)≤Real.log (T:ℝ)+Real.log U:=by
    rw [← Real.log_mul hTp.ne' hUp.ne']
    exact Real.log_le_log (by linarith [hN T hT]) hNT
  have Hlog2:Real.log 2≤Real.log (2*(T:ℝ)):=Real.log_le_log (by norm_num) (by linarith)
  have HlogT:Real.log (T:ℝ)≤Real.log (2*(T:ℝ)):=Real.log_le_log hTp (by linarith)
  have hlog2:0<Real.log 2:=Real.log_pos (by norm_num)
  have Hscale:1≤Real.log (2*(T:ℝ))/Real.log 2:=(le_div_iff₀ hlog2).mpr (by simpa using Hlog2)
  have Hconst:a/Real.pi*Real.log (N T)+2≤C0*Real.log (2*(T:ℝ)):=by
    dsimp [C0]
    have A1:=mul_le_mul_of_nonneg_left Hlog (show 0≤a/Real.pi by positivity)
    have A2:=mul_le_mul_of_nonneg_left HlogT (show 0≤a/Real.pi by positivity)
    have A3:=mul_le_mul_of_nonneg_left Hscale (Real.log_nonneg hU)
    have A4:=mul_le_mul_of_nonneg_left A3 (show 0≤a/Real.pi by positivity)
    have A5:=mul_le_mul_of_nonneg_left Hscale (show 0≤(2:ℝ) by norm_num)
    have E:(a / Real.pi * (1 + Real.log U / Real.log 2) + 2 / Real.log 2)*Real.log (2*(T:ℝ)) = a/Real.pi*Real.log (2*(T:ℝ)) + a/Real.pi*(Real.log U*(Real.log (2*(T:ℝ))/Real.log 2)) + 2*(Real.log (2*(T:ℝ))/Real.log 2):=by ring
    rw [E]
    linarith only [A1,A2,A4,A5,show a/Real.pi*(Real.log (T:ℝ)+Real.log U)=a/Real.pi*Real.log (T:ℝ)+a/Real.pi*Real.log U by ring,show a/Real.pi*(Real.log U*1)=a/Real.pi*Real.log U by ring]
  change S.card≤((Icc (k M) (k T)) ×ˢ (range L)).card at Hcard
  rw [card_product,card_range] at Hcard
  have Hcast: (S.card:ℝ)≤((Icc (k M) (k T)).card:ℝ)*(L:ℝ):=by exact_mod_cast Hcard
  rw [show ((Icc (k M) (k T)).card:ℝ)=((k T:ℤ):ℝ)+1-(k M:ℝ) by exact_mod_cast hcardZ] at Hcast
  exact (Hcast.trans (mul_le_mul_of_nonneg_right (Hfloor.trans Hconst) (by positivity))).trans_eq (by ring)

#print axioms count_large
end HilbertNearZeroCount
