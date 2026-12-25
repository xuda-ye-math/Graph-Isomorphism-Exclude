module

public import Isomorphism.First.Quartic.Ordinary.RowReturn.Measured
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Pull
public import GIReduce.Bound.Ordinary.Enlarge.Original

@[expose] public section

/-!
# The ordered product of the two aligned side groups

Keep both the original carrier actions and the simultaneous top and
mark actions of the same source generators. These are parallel columns
of the lifting computation. The pair of images can lose information,
so its kernel must also be recovered.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Rows

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked.Presented
open GI.RAM.ShortRead

namespace Instance

variable {b : Bool} (x : Instance b)

abbrev display := x.source.presented b
abbrev single := (Side.joint x.display).comp (Side.image x.display)
abbrev square := Wreath.square (Side.joint x.display)
abbrev origins := (x.s.left x.w).source (x.s.right x.w)

end Instance

namespace Measured

variable {α : Type} {Γ : Formula.Context α} {b : Bool} {x : α → Instance b}
    (h : Measured Γ x)

include h

theorem originals : PermList Γ
    (fun i => (x i).origins.map (Side.ambient (x i).display).action) :=
  Diagonal.product (fun i => (x i).act) h.data.degree
    (fun i => ((x i).s.left (x i).w).generators)
    (fun i => ((x i).s.right (x i).w).generators) h.data.left h.data.right

variable (o : First.Quartic.Inflation.Affine.Height.Operations)
include o

theorem single (l : ∀ i, List (x i).source.D)
    (hl : PermList Γ (fun i => (l i).map (x i).act)) :
    PermList Γ (fun i => (l i).map (x i).single) := by
  let p := fun i => (x i).source.Q.subtype.comp (x i).source.top
  let q := fun i => ((x i).source.projection b).points
  exact Atom.Pointwise.join_list l (fun i => p i) (fun i => (x i).single) (fun i => q i)
    h.top.degree (h.count o) (h.data.topTables h.top l hl) (h.marks o l hl)
    (fun i g => Lift.left (p i g,q i g)) (fun i g => Lift.right (p i g,q i g))

theorem images : PermList Γ
    (fun i => (x i).origins.map ((x i).square.comp (Side.both (x i).display))) :=
  Diagonal.product (fun i => (x i).single) (h.top.degree.add (h.count o))
    (fun i => ((x i).s.left (x i).w).generators)
    (fun i => ((x i).s.right (x i).w).generators)
    (h.single o _ h.data.left) (h.single o _ h.data.right)

theorem pull (z : ∀ i, Option (GeneratorCoset
      (((x i).source.Q × Perm ((x i).F.markCount b)) ×
       ((x i).source.Q × Perm ((x i).F.markCount b)))))
    (hz : Word Γ (fun i => Pullback.reply (x i).square (z i))) :
    Word Γ (fun i => Pullback.reply (Side.ambient (x i).display).action
      (Tables.shrink (Side.ambient (x i).display)
        (((x i).s.left (x i).w).original ((x i).s.right (x i).w) |>.pullAnswer 1 (z i)))) := by
  let m := h.data.degree.add h.data.degree
  let n := h.top.degree.add (h.count o)
  exact Paired.pull (fun i => Side.ambient (x i).display) (fun i => (x i).square)
    (fun i => Wreath.square_injective _ (Side.joint_injective (x i).display))
    (fun i => Side.both (x i).display) (fun i => ⟨(x i).origins,1⟩) z m (n.add n)
    (Paired.all _ _ m h.originals) (Paired.all _ _ (n.add n) (h.images o)) hz

end Measured

end GI.Quartic.OrdinaryRAM.Regular.Rows

