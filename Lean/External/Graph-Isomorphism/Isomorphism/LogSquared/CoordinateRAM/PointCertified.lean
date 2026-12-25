module

public import Isomorphism.LogSquared.CoordinateRAM.PointAnchor

@[expose] public section

/-! # Keep the representative and the transporting word attached to one branch -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape


namespace Branch
variable {b : α → Branch}

abbrev action (v : Branch) := v.z.R.blockPerm v.z.c v.z.main v.z.O


def Ordered {H S : Type} [Group H] {π : H →* Equiv.Perm S} (D : SlotOrbit π)
    (s : List H) (xs : List S) : Prop :=
  ∀ (ft : Fintype S) (de : DecidableEq S) (x : S),
    D.embed (D.kind x) = @SlotOrbit.first _ _ _ π ft de s xs x ∧
    D.transport x = @SlotOrbit.route _ _ _ π ft de s xs x

theorem ordered {H S : Type} [Group H] (π : H →* Equiv.Perm S)
    [F : Fintype S] [E : DecidableEq S] (s : List H) (hs : listGroup s = ⊤)
    (xs : List S) (hxs : ∀ x, x ∈ xs) :
    Ordered (SlotOrbit.scan π s hs xs hxs) s xs := by
  intro ft de x
  have ef : ft = F := Subsingleton.elim _ _
  have ed : de = E := Subsingleton.elim _ _
  subst ft de
  exact ⟨rfl,rfl⟩

def Scanned (v : Branch) : Prop := Ordered v.D v.inside v.z.rawBlocks

theorem scanned (z : Input) [Fintype (Whole z.C z.c z.main z.O)]
    (s : List z.R.group) (hs : listGroup s = z.R.limit z.c z.main z.O) :
    (scan z s hs).Scanned := by
  dsimp only [Scanned,scan,Row.scanBlocks,Input.rawBlocks]
  with_reducible_and_instances
    exact ordered (z.R.blockPerm z.c z.main z.O) (z.R.inside z.c z.main z.O s hs)
      (z.R.inside_top z.c z.main z.O s hs)
      (z.R.blockList z.c z.main z.O) (z.R.listed z.c z.main z.O)

end Branch
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
