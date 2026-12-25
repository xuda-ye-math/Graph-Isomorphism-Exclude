module

public import GIReduce.LogSquared.Coordinates.RowFunding
public import GIReduce.Vector.Affine.Entries.Number

@[expose] public section

/-!
# The concrete domain and the generators used in a lifted comparison
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

variable [Fintype (Whole C c main O)] (s : List R.group) (hs : listGroup s = R.limit c main O)

abbrev tableAt := R.layout c main O (R.scanBlocks c main O s hs)
abbrev costs := R.widthByType c main O (R.scanBlocks c main O s hs)

abbrev atlas := Atlas (R.tableAt c main O s hs) (R.costs c main O s hs)
  (Cutoff.slots N.action.weight) p

theorem available : Nonempty (R.atlas c main O s hs) :=
  (R.linear c main O _).atlas

omit [Fintype (Whole C c main O)] in
theorem inj : Function.Injective (R.incl c main O) :=
  R.group.subtype_injective.comp (R.here c main O).subtype_injective

abbrev originalPerm := N.numbered.toPerm.comp (R.incl c main O)

omit [Fintype (Whole C c main O)] in
theorem original_faithful : Function.Injective (R.originalPerm c main O) :=
  N.numberedDomain.faithful.comp (R.inj c main O)

variable (D : R.atlas c main O s hs)

abbrev above := D.raised (R.joint c main O s hs)

theorem above_eq : listGroup (R.above c main O s hs D) =
    (R.φ c main O s hs).range.comap D.projection :=
  (D.raised_exact (R.joint c main O s hs)).trans
    (congrArg (Subgroup.comap D.projection) (R.joint_exact c main O s hs))

def degree (d m : ℕ) := Cutoff.slots m * 2^(Cutoff.width d m ^ 2)

theorem above_size : (R.above c main O s hs D).length ≤ s.length + degree d N.action.weight := by
  apply (D.raised_length (R.linear c main O _) _).trans
  rw [R.joint_size]
  exact le_rfl

theorem degree_bound : Nat.card D.lifted.Point ≤ degree d N.action.weight :=
  D.domain (R.linear c main O _)
end Row

end Native
end

end GI.LogSquared.Coordinates

