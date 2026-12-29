import Hilbert18RankRounding
import Mathlib.Data.Fintype.Card
open Finset
namespace Hilbert18FinRankBounds
open Hilbert18RankRounding
theorem rank_bounds_fin (N l u:ℕ)(P:Fin N→Prop) [DecidablePred P]
    (hl:l≤N) (hlo:∀ j:Fin N,j.val<l→P j)
    (hhi:∀ j:Fin N,P j→j.val<u):
    l≤Fintype.card {j:Fin N // P j} ∧ Fintype.card {j:Fin N // P j}≤u := by
  constructor
  · let f:Fin l→{j:Fin N // P j}:=fun j=>⟨⟨j.val,j.isLt.trans_le hl⟩,hlo _ j.isLt⟩
    have H:Function.Injective f:=by intro x y h;apply Fin.ext;exact congrArg (fun z:{j:Fin N // P j}=>z.val.val) h
    simpa using Fintype.card_le_of_injective f H
  · let f:{j:Fin N // P j}→Fin u:=fun j=>⟨j.val.val,hhi _ j.property⟩
    have H:Function.Injective f:=by intro x y h;apply Subtype.ext;apply Fin.ext;change x.val.val=y.val.val;exact congrArg (fun z:Fin u=>z.val) h
    simpa using Fintype.card_le_of_injective f H
theorem phase_rank_bounds_fin (N m:ℕ)(P:Fin N→Prop) [DecidablePred P]
    (x δ C:ℝ)(V:Fin N→ℝ) (hδ:0≤δ)(hC:δ<C)(hxl:0≤x-C)
    (hm:⌊x-C⌋₊≤m)(hmN:m≤N)
    (happrox:∀ j:Fin N,j.val<m→|V j-((j.val:ℝ)+1-x)|≤δ)
    (hP:∀ j:Fin N,j.val<m→(P j↔V j<0)) (hcut:∀ j:Fin N,P j→j.val<m):
    ⌊x-C⌋₊≤Fintype.card {j:Fin N // P j} ∧ Fintype.card {j:Fin N // P j}≤⌊x+C⌋₊ := by
  apply rank_bounds_fin N _ _ P (hm.trans hmN)
  · intro j hj
    have hjm:=hj.trans_le hm
    have hn:j.val+1≤⌊x-C⌋₊:=by omega
    have hc:(j.val:ℝ)+1≤x-C:=(by exact_mod_cast hn : (j.val:ℝ)+1≤(⌊x-C⌋₊:ℝ)).trans (Nat.floor_le hxl)
    apply (hP j hjm).mpr
    have H:=abs_le.mp (happrox j hjm)
    linarith
  · intro j hj
    have hjm:=hcut j hj
    have Hv:V j<0:=(hP j hjm).mp hj
    have H:=abs_le.mp (happrox j hjm)
    have hc:(j.val:ℝ)+1≤x+C:=by linarith
    have Hn:j.val+1≤⌊x+C⌋₊:=(Nat.le_floor_iff (by linarith :0≤x+C)).mpr (by exact_mod_cast hc)
    omega
#print axioms rank_bounds_fin
#print axioms phase_rank_bounds_fin
end Hilbert18FinRankBounds
