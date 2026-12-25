module

public import Isomorphism.LogSquared.AlphabetRAM.Detect
public import Isomorphism.LogSquared.LocalRAM.ChiefRoster
public import Isomorphism.LogSquared.QuotientRAM.Orders

@[expose] public section

/-! # An ordered transversal for the element alphabet -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.Alphabet
open GI.LogSquared.QuotientChief
open GI.LogSquared.Wide.Wire.CoordinatePlay (large)
open GI.Tables.Fixed.Recognition
open GI.RAM.First.Affine.Chart
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m k : ℕ} (c : Cover (Fin m))


namespace Elements

open GI.LogSquared.Wide.BuildChain GI.Tables.Fixed
open GI.RAM.First.Quartic.Inflation.Affine.Nonprincipal

def upper : Level (Morphism.view c) where
  group := ⊤
  normal := inferInstance
  gens := (base c).reduce c.generators
  generated := ((base c).reduce_eq _).trans c.generated
  short := (base c).reduce_bound _

def lower : Level (Morphism.view c) where
  group := c.denominator
  normal := c.normal
  gens := (base c).reduce c.relations
  generated := ((base c).reduce_eq _).trans c.denominator_generated
  short := (base c).reduce_bound _

theorem span :
    width (Morphism.view c).D (lower c) (upper c) = Nat.card c.denote := by
  rw [width,(Morphism.view c).D.order_eq,(Morphism.view c).D.order_eq,
    (upper c).generated,(lower c).generated]
  change Nat.card (⊤ : Subgroup c.group) / Nat.card c.denominator = _
  rw [Subgroup.card_top,← c.order,Nat.mul_div_cancel_left _ Nat.card_pos]

local instance viewFinite : Finite (Morphism.view c).G := inferInstanceAs (Finite c.group)

def transversal : Transversal c.denominator (⊤ : Subgroup c.group) :=
  representatives (Morphism.view c).D (lower c) (upper c) le_top

abbrev reps := (transversal c).reps

theorem size : (reps c).length = Nat.card c.denote :=
  (transversal c).length.trans
    ((width_eq (Morphism.view c).D (lower c) (upper c) le_top).symm.trans (span c))

def index : Fin (reps c).length ≃ c.denote :=
  Equiv.ofBijective (fun j => c.project ((reps c).get j)) (by
    constructor
    · intro i j h
      exact (transversal c).injective (Subtype.ext h)
    intro g
    obtain ⟨x,rfl⟩ := c.project_surjective g
    obtain ⟨y,hy,e⟩ := (transversal c).covers x (Subgroup.mem_top _)
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hy
    exact ⟨i,e⟩)

theorem value (i : Fin (reps c).length) : index c i = c.project ((reps c).get i) := rfl

end Elements

end GI.LogSquared.Alphabet
end
