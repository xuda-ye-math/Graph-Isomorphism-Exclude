module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Catalog
public import Isomorphism.First.Enumeration.Mixed.Atoms.Key
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Route

@[expose] public section

/-!
# Local entries of a mixed row in the common product
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)


abbrev DataGroup := ∀ j, z.localTypes j

abbrev lists (j : z.orbit.Rep) := (z.smallGroup (z.orbit.embed j)).roster

abbrev injectAt (a : z.Small) : z.SlotValue (z.representative a) →* z.DataGroup :=
  LocalProduct.insert z.localTypes (z.orbit.kind a)

abbrev component (a : z.Small) (u : z.DataGroup) : z.SlotValue (z.representative a) :=
  u (z.orbit.kind a)

abbrev localEntries (a : z.Address) : List z.DataGroup :=
  let : DecidableEq z.DataGroup := z.display.dec
  (z.table.rosterAt (LocalProduct.localList z.localTypes z.lists) a).dedup.map Subtype.val

theorem component_inject (a : z.Small) (u : z.SlotValue (z.representative a)) :
    z.component a (z.injectAt a u) = u :=
  LocalProduct.extract z.localTypes (z.orbit.kind a) u

theorem entries_small (a : z.Small) :
    z.localEntries (.inl a) = (z.items (z.representative a)).map (z.injectAt a) := by
  let : DecidableEq z.DataGroup := z.display.dec
  let j := z.orbit.kind a
  let : DecidableEq (z.localTypes j) := (z.smallGroup (z.orbit.embed j)).dec
  change ((LocalProduct.localList z.localTypes z.lists j).dedup.map Subtype.val) = _
  rw [LocalProduct.localList,List.dedup_map_of_injective
    (LocalProduct.iso z.localTypes j).injective,List.map_map]
  rfl

theorem entries_large (b : Σ t, LetterType z.labels t) :
    z.localEntries (.inr b) = [1] := by
  let : DecidableEq z.DataGroup := z.display.dec
  change ([1] : List (⊥ : Subgroup z.DataGroup)).dedup.map Subtype.val = _
  rw [List.dedup_cons_of_notMem (by simp),List.dedup_nil]
  rfl

theorem entries_copies (a b : z.Address) (h : z.table.color a = z.table.color b) :
    z.localEntries a = z.localEntries b := by
  rcases a with a|a <;> rcases b with b|b
  · have e : z.orbit.kind a = z.orbit.kind b := Sum.inl.inj h
    rw [z.entries_small a,z.entries_small b]
    exact congrArg (fun j => (z.items (z.orbit.embed j)).map
      (LocalProduct.insert z.localTypes j)) e
  · exact (Sum.inl_ne_inr h).elim
  · exact (Sum.inr_ne_inl h).elim
  rw [z.entries_large a,z.entries_large b]

theorem entries_unique (a : z.Small) : (z.localEntries (.inl a)).Nodup := by
  rw [z.entries_small]
  exact (z.items_distinct _).map (Function.LeftInverse.injective (z.component_inject a))

theorem reinsert (a : z.Small) (u : z.DataGroup) (hu : u ∈ z.localEntries (.inl a)) :
    z.injectAt a (z.component a u) = u := by
  rw [z.entries_small] at hu
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hu
  rw [z.component_inject]
end GI.Vector.Affine.Frame.Chief.AtomRow

end
