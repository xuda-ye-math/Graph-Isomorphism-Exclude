module

public import GITheory.LogSquared.Exceptional.FoldCover
public import GITheory.Group.Height.Outer.Geck.Small.Eight

@[expose] public section

/-!
# Outer solvability above the small diagram cutoff
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

open GI.Geck

set_option exponentiation.threshold 1024 in
theorem diagram_outer {T : Type} [Group T] [Finite T] [Group.IsPerfect T]
    (h : Simple.DiagramExceptional.{0,0} T) (hl : 2^1024 < Nat.card T) :
    Group.IsSolvable (Simple.Outer T) := by
  obtain ⟨I,M,N,_,_,_,P,_,b,D,p,_,m,e,hm,ht,J,hJ,q,hq,hc⟩ := h
  by_cases hs : p^m ≤ 8
  · exact (hl.not_ge (diagram_tiny_eight D ht hm hs J q hq)).elim
  have he : 0 < e := by rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  obtain ⟨δ,hδ,_⟩ := GI.Geck.subfield p hm he
  have hk : 8 < Nat.card (GaloisField p m) := by
    rw [GaloisField.card p m hm.ne']
    exact Nat.lt_of_not_ge hs
  exact Fold.cover_outer ht D (iterateFrobeniusEquiv _ p m) δ hδ hk J hJ q hq hc

end GI.LogSquared.Exceptional
end

