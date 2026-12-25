module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Panels.Blocks
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Pull
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Columns
public import GIReduce.Abelian.Types.Ordinary.Quartic.Direct

@[expose] public section

/-!
# Returning from a pair of panels

The first block of the paired cover gives the faithful first action.
It suffices to read this column of the returned coset, independently
of its tag. The same compression routine serves every chart return.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Linked
open Aligned.Common (reduced_list subgroup_list)

variable {α β : Type} {Γ : Context α} {d m l s k n : α → ℕ}
    {G H Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, Group (Q i)]
    {D : ∀ i, Linked.Window (Q i) (k i) (n i)}

open GI.RAM.ShortRead.Pullback

namespace Panels

variable {P : ∀ i, Panel (D i) (G i)} {R : ∀ i, Panel (D i) (H i)}
    {M : ∀ i, Numbered (d i) (m i) (G i)} {N : ∀ i, Numbered (d i) (l i) (H i)}
    {U : ∀ i, Numbered (d i) (s i) (Q i)} (h : Panels Γ P R M N U)
include h

theorem readFirst (z : ∀ i, Option (GeneratorCoset ((P i).Pairs (R i))))
    (hz : Word Γ (fun i => reply ((P i).paired (R i) (M i) (N i) (U i)).cover (z i))) :
    Word Γ (fun i => reply ((M i).action.comp ((P i).left (R i))) (z i)) := by
  have ht : Column Γ (fun i => (P i).numbering (R i) (M i) (N i) (U i))
      (fun i => (M i).action.comp ((P i).left (R i))) :=
    ⟨h.left.degree.add h.right.degree,h.left.degree,h.cover,h.blocks.1⟩
  exact ht.change z hz

end Panels
end GI.RAM.Quartic.Focus

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}
    [∀ i, DecidableEq (X i).H] (h : Data Γ X)

include h

theorem packed (z : ∀ i, Option (GeneratorCoset (X i).H))
    (hz : Word Γ (fun i => reply (X i).cover (z i))) :
    Word Γ (fun i => reply (X i).cover ((X i).C.packed (z i))) :=
  QuarticProjection.Cyclic.shorten (fun i => (X i).cover) (fun i => (X i).C.view.faithful)
    (fun i => (X i).C.view.member) (fun i => (X i).C.view.member_iff) z h.degree hz

end Data
end GI.Quartic.Large.Linear.Jobs.ChartRAM

