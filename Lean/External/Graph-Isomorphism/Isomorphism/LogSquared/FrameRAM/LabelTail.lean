module

public import Isomorphism.LogSquared.FrameRAM.LabelResult
public import Isomorphism.LogSquared.FrameRAM.TailWord

@[expose] public section

/-! # The ordered passive permutation and the separating family of labels -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.QuarticProjection
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead Node
variable {I S Y : Type} {T : I → Type} [Group S] [∀ j, Group (T j)]
    (d : RegularOrder T Y) (u : S →* Full T Y) (hu : Function.Injective u)

def back : S →* Perm d.tail.rows.length :=
  (RegularOrder.number d.tail).permCongrHom.toMonoidHom.comp ((MonoidHom.snd _ _).comp u)

include hu in
theorem separates (x y : S) (he : back d u x = back d u y)
    (hf : ∀ j, label u j x = label u j y) : x = y :=
  hu (Prod.ext (funext hf) ((RegularOrder.number d.tail).permCongrHom.injective he))

theorem solvable (P : Subgroup (Equiv.Perm Y)) [Group.IsSolvable P]
    (hs : ∀ g, (u g).2 ∈ P) : Group.IsSolvable (back d u).range := by
  let q := ((MonoidHom.snd _ _).comp u).codRestrict P hs
  apply GI.FiniteAlgebra.solvable_range_via q (MonoidHom.id S) _ (by infer_instance)
  intro x hx
  have h₂ : (u x).2 = 1 := congrArg Subtype.val (show q x = 1 from hx)
  exact (congrArg (RegularOrder.number d.tail).permCongrHom h₂).trans (map_one _)

variable [∀ j, Fintype (T j)] [∀ j, DecidableEq (T j)]

def response (hs : Group.IsSolvable (back d u).range) (p : Coupling.Pair S) : p.Reply :=
  solve (d.action.comp u) (d.faithful.comp hu) d.sites (label u) (back d u)
    hs p (separates d u hu)

end GI.LogSquared.FrameRAM.ListedPair
end
