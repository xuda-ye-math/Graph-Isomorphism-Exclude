module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Fill

@[expose] public section

/-!
# Returning either failure or a complete framed matrix
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


namespace Source

variable (s : Source)

def resultPacket : Option s.Grid → Bits
  | none => [false]
  | some w => true :: s.matrix w

abbrev finish (r : s.Row) (w : s.Grid) (c : s.Pivot) :=
  Sparse.finish s.roster s.base c.1 c.2.rep r w

end Source

namespace Record

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {r : ∀ i, (u i).Row} {w : ∀ i, (u i).Grid}
    (first : Record Γ u r) (second : Cells Γ u w) (c : ∀ i, (u i).Pivot)
    (pivot : ∀ i, (u i).pick (r i) = some (c i))
    (blank : ∀ i, (u i).Blank (w i) (c i).1)

include first second pivot blank

theorem recover :
    Word Γ (fun i => (u i).resultPacket ((u i).finish (r i) (w i) (c i))) := by
  apply cases_word (second.ready (fun i => (c i).1) blank)
  · let e := @Subtype.val α (fun i => (u i).Ready (w i) (c i).1)
    have repaired : Repair (Γ.reindex e) (fun z => u (e z)) (fun z => r (e z))
        (fun z => w (e z)) (fun z => c (e z)) :=
      ⟨first.pull e id (fun _ _ => rfl),second.pull e id (fun _ _ => rfl),
        fun z => pivot (e z),fun z => blank (e z),fun z => z.property⟩
    apply ((Word.bit _ true).append repaired.cells.matrix).congr
    intro z
    rw [Source.finish,Sparse.finish,ite_eq_left z.property]
    rfl
  · apply (Word.bit _ false).congr
    intro z
    rw [Source.finish,Sparse.finish,ite_eq_right z.property]
    rfl

end Record

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
