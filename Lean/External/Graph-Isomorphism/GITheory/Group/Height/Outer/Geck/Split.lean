module

public import GITheory.Group.Height.Outer.Geck.Collect.Large
public import GITheory.Group.Height.Outer.Geck.Small.Split
public import GITheory.Group.Height.Outer.Wilson.Solvable
public import GITheory.Group.Height.Outer.Ree.Solvable

@[expose] public section

/-!
# The local outer bound for the split exceptional families

The only numerical root data needed are the rank and the number of
roots. The full matrix group is used for the Bruhat decomposition,
and the result is transferred to the given central image. Together
with the Suzuki and Ree calculations this leaves the diagram-field
case in the reduction from the explicit classification.
-/

namespace GI.Geck

open RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]

theorem SplitType.counts (h : SplitType b) : Nat.card ι ≤ 240 ∧ b.support.card ≤ 8 := by
  rcases h with h|h|h|h|h
  · exact ⟨(h.card Code.g2).trans (by decide),by rw [h.rank]; decide⟩
  · exact ⟨(h.card Code.f4).trans (by decide),by rw [h.rank]; decide⟩
  · exact ⟨(h.card Code.e6).trans (by decide),by rw [h.rank]; decide⟩
  · exact ⟨(h.card Code.e7).trans (by decide),by rw [h.rank]; decide⟩
  exact ⟨h.card Code.e8,by rw [h.rank]⟩

end GI.Geck

namespace GI.Height.OuterBudget

open GI.Simple GI.Geck.Bruhat

variable {T : Type} [Group T] [Finite T]

theorem Low.of_split (h : SplitExceptional.{0,0} T) : Low T := by
  obtain ⟨I,M,N,_,_,_,P,_,b,hb,K,_,_,p,hp,hk⟩ := h
  obtain ⟨s⟩ := split_coloring hb
  obtain ⟨hi,hr⟩ := hb.counts
  by_cases hq : 5 < Nat.card K
  · exact split_large s hi hq p hp hk
  exact split_small s hi hr (by omega) p hp

theorem Estimates.of_diagram (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      2^1024 < Nat.card S → DiagramExceptional.{0,0} S → Low S) :
    Estimates := by
  apply Estimates.of_non_smallRee main
  intro S _ _ _ _ _ hs _ _ _ _ _ _ hm
  rcases hm with hw|hp|hd
  · exact Low.of_largeRee hw
  · exact Low.of_split hp
  exact h S hs hd

end GI.Height.OuterBudget
