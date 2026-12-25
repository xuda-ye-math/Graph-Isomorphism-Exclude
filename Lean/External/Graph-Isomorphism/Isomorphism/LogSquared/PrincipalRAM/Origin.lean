module

public import Isomorphism.LogSquared.PrincipalRAM.Roster
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Cursor
public import GIMachine.Quartic.Elimination.Project

@[expose] public section

/-!
# The visible origin and the translated target
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

structure Origin extends Source where
  v : toSource.N.V
  fixed : toSource.task.leaf.job.origin = some v

namespace Origin

variable (z : Origin)

abbrev target := z.task.leaf.job.target + z.v

end Origin

variable {α : Type}

structure Seen (Γ : Formula.Context α) (u : α → Origin) : Prop where
  data : Fields Γ (fun i => (u i).toSource)
  origin : Word Γ (fun i => Elimination.row (u i).N.coords.tests (u i).v)

namespace Seen

variable {Γ : Formula.Context α} {u : α → Origin}

theorem target (h : Seen Γ u) :
    Word Γ (fun i => Elimination.row (u i).N.coords.tests (u i).target) := by
  have hz := Elimination.zero_row (fun i => (u i).N.coords.tests) h.data.leaf.width
  have hn := Elimination.sub_row h.data.leaf.prime hz h.origin
  apply (Elimination.sub_row h.data.leaf.prime h.data.leaf.target hn).congr
  intro i
  rw [zero_sub,sub_neg_eq_add]

theorem pull (h : Seen Γ u) {β : Type} {Δ : Formula.Context β} (e : β → α)
    (r : Γ.Key → Δ.Key) (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Seen Δ (fun z => u (e z)) :=
  ⟨h.data.pull e r he,h.origin.pull e r he⟩

end Seen

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPrincipal
