module

public import Isomorphism.LogSquared.FrameRAM.OrderedMeet

@[expose] public section

/-! # Compute the row subgroup that is invisible outside the batch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable {b : Sheet} {l : List b.node.v.P.I} (D : b.node.Book l)
    (w : b.Hit) (x : b.Mark) (t : b.group)


open GI.Service
variable (ys : List b.node.Y) (m : b.node.Meets)

abbrev locker {b : Sheet} (x : b.Mark) :=
  Batch.localGroup (b.node.inside b.B) b.marks x

def Hit.common := Overlap.gens (Overlap.base m) ((w.stabilizers D x).map b.group.subtype)
    (b.node.supportedList l ys b.B)

theorem Hit.common_eq : listGroup (w.common D x ys m) =
    (b.stop x).map b.group.subtype ⊓ listGroup (b.node.supportedList l ys b.B) := by
  unfold Hit.common
  rw [Overlap.exact,listGroup_map,w.stabilizes D x]

theorem Hit.sub : listGroup (w.common D x ys m) ≤ b.group := by
  rw [w.common_eq D x ys m]
  rintro _ ⟨⟨g,_,rfl⟩,_⟩
  exact g.property

def Hit.lockList := liftList b.group (w.common D x ys m) (w.sub D x ys m)

theorem Hit.lock_eq (full : ∀ i, i ∈ l) (points : ∀ y, y ∈ ys) :
    listGroup (w.lockList D x ys m) = locker x := by
  unfold Hit.lockList
  rw [liftList_eq,w.common_eq D x ys m,
    b.node.supported_eq l ys b.B full points]
  ext g
  exact and_congr (Subgroup.mem_map_iff_mem b.group.subtype_injective) Iff.rfl

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
