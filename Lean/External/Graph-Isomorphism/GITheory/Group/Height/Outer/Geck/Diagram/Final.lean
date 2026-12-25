module

public import GITheory.Group.Height.Outer.Geck.Diagram.Large
public import GITheory.Group.Height.Outer.Geck.Small.Eight
public import GITheory.Group.Height.Outer.Geck.Split

@[expose] public section

/-!
# The local outer estimate from the explicit classification

The two diagram types complete the exceptional families. For small
fields the whole split group fits the bounded-order case. For larger
fields the fixed matrix group has the ordered root coordinates needed
for the orbit-permutation bound. No outer solvability premise is used.
-/

namespace GI.Height.OuterBudget

open GI.Simple GI.Geck GI.Geck.Bruhat

theorem Low.of_diagram {T : Type} [Group T] [Finite T] [Group.IsPerfect T]
    (h : DiagramExceptional.{0,0} T) : Low T := by
  obtain ⟨I,M,N,_,_,_,P,_,b,D,p,_,m,e,hm,ht,J,hJ,q,hq,hc⟩ := h
  by_cases hs : p^m ≤ 8
  · exact diagram_tiny_eight_low D ht hm hs J q hq
  have he : 0 < e := by rcases ht with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  obtain ⟨δ,hδ,_⟩ := GI.Geck.subfield p hm he
  have hk : 8 < Nat.card (GaloisField p m) := by
    rw [GaloisField.card p m hm.ne']
    exact Nat.lt_of_not_ge hs
  exact folded_large ht D (iterateFrobeniusEquiv _ p m) δ hδ hk J hJ q hq hc

theorem Estimates.of_classification (main : ExplicitClassification.{0}) : Estimates := by
  apply Estimates.of_diagram main
  intro S _ _ _ _ _ hd
  exact Low.of_diagram hd

end GI.Height.OuterBudget
