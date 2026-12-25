module

public import Isomorphism.SingleExponential.Chief.Atoms.Catalog
public import Isomorphism.SingleExponential.Chief.Atoms.Large
public import Isomorphism.First.Enumeration.Mixed.Atoms.Components

@[expose] public section

/-!
# A mixed display with bounded words and lifted independent entries
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule
attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)

section

open Coordinate

variable {b : ℕ} {U : Chart N} {i : Fin U.count} {F V : Type}
    [Field F] [AddCommGroup V] [Module F V] {A : U.Action i F V} (D : WideLabel A b)

abbrev DisplayRoster := Chart.Action.RosterData D.layout (adaptiveWidth d N.dimension)

def withRoster (R : DisplayRoster D) : WideLabel A b :=
  { D with formal := { D.formal with toRosterData := R } }

end

abbrev shortLists (j : z.orbit.Rep) := z.shortRoster (z.orbit.embed j)

def shortData : DisplayRoster z.display :=
  let : DecidableEq z.DataGroup := z.display.dec
  let : DecidableEq z.Address := z.display.decX
  z.table.roster (adaptiveWidth d N.dimension) z.positions z.positions_full z.positions_nodup
    (LocalProduct.localList z.localTypes z.shortLists)
    (LocalProduct.localList_full z.localTypes z.shortLists
      (fun j => z.shortRoster_full (z.orbit.embed j)))
    (fun x => (LocalProduct.size z.localTypes (z.orbit.kind x)).le.trans
      (z.smallGroup (z.representative x)).size)

def shortDisplay : Coordinate.WideLabel z.action C.sourceWeight :=
  withRoster z.display z.shortData

theorem shortDisplay_respects : z.shortDisplay.Respects := z.display_respects

def shortRouting (w : z.table.AmbientAt) : z.Routing w where
  small a := z.shortPreimage (z.representative a)
    (z.component a (w.val.base (.inl (z.source w a))))
  small_ok a := z.shortPreimage_eq (z.representative a) _
  big := z.largeLift w
  big_ok := z.largeLift_ok w

abbrev shortEntries (a : z.Address) : List z.DataGroup :=
  let : DecidableEq z.DataGroup := z.display.dec
  (z.table.rosterAt (LocalProduct.localList z.localTypes z.shortLists) a).dedup.map Subtype.val

theorem shortEntries_small (a : z.Small) :
    z.shortEntries (.inl a) = (z.shortItems (z.representative a)).map (z.injectAt a) := by
  let : DecidableEq z.DataGroup := z.display.dec
  let j := z.orbit.kind a
  let : DecidableEq (z.localTypes j) := (z.smallGroup (z.orbit.embed j)).dec
  change ((LocalProduct.localList z.localTypes z.shortLists j).dedup.map Subtype.val) = _
  rw [LocalProduct.localList,List.dedup_map_of_injective
    (LocalProduct.iso z.localTypes j).injective,List.map_map]
  rfl

theorem shortEntries_large (b : Σ t, LetterType z.labels t) :
    z.shortEntries (.inr b) = [1] := by
  let : DecidableEq z.DataGroup := z.display.dec
  change ([1] : List (⊥ : Subgroup z.DataGroup)).dedup.map Subtype.val = _
  rw [List.dedup_cons_of_notMem (by simp),List.dedup_nil]
  rfl

theorem shortEntries_copies (a b : z.Address) (h : z.table.color a = z.table.color b) :
    z.shortEntries a = z.shortEntries b := by
  rcases a with a|a <;> rcases b with b|b
  · have e : z.orbit.kind a = z.orbit.kind b := Sum.inl.inj h
    rw [z.shortEntries_small a,z.shortEntries_small b]
    exact congrArg (fun j => (z.shortItems (z.orbit.embed j)).map
      (LocalProduct.insert z.localTypes j)) e
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  rw [z.shortEntries_large a,z.shortEntries_large b]

theorem shortEntries_unique (a : z.Small) : (z.shortEntries (.inl a)).Nodup := by
  rw [z.shortEntries_small]
  exact (z.shortItems_distinct _).map (Function.LeftInverse.injective (z.component_inject a))

theorem shortReinsert (a : z.Small) (u : z.DataGroup) (hu : u ∈ z.shortEntries (.inl a)) :
    z.injectAt a (z.component a u) = u := by
  rw [z.shortEntries_small] at hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  rw [z.component_inject]

end GI.Vector.Affine.Frame.Chief.AtomRow
