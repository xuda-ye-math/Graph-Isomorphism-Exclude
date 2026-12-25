module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Orbit

@[expose] public section

/-!
# One copy of each local group inside a common wreath base
-/

namespace GI.LogSquared.Coordinates


noncomputable section
namespace OrbitTable
open Equiv GI.Vector.Coordinates GI.Vector.Source

variable {H S Z : Type} [Group H] {π : H →* Perm S} (D : SlotOrbit π)
    (A : S → Type) [∀ i, Group (A i)] [DecidableEq S]

abbrev Base := ∀ j : D.Rep, A (D.embed j)

abbrev insert (j : D.Rep) : A (D.embed j) →* Base D A :=
  LocalProduct.insert (fun i : D.Rep => A (D.embed i)) j

abbrev groups (j : D.Rep) := LocalProduct.groups (fun i : D.Rep => A (D.embed i)) j

abbrev equivalence (j : D.Rep) : A (D.embed j) ≃* groups D A j :=
  LocalProduct.iso (fun i : D.Rep => A (D.embed i)) j

theorem injective (j : D.Rep) : Function.Injective (insert D A j) :=
  fun _ _ he => (equivalence D A j).injective (Subtype.ext he)

variable {Ω : Z → Type} [∀ z, Fintype (Ω z)] [∀ z, DecidableEq (Ω z)]
    (B : ∀ z, Fin 4 → Finset (Ω z))
    (q : ∀ x : S, SlotOrbit.Fix π x →* A x)

abbrev table := Atoms.mixed B D.kind (groups D A)

def read (j : D.Rep) : SlotOrbit.Fix π (D.embed j) →* groups D A j :=
  (equivalence D A j).toMonoidHom.comp (q (D.embed j))

def shift : (table D A B).Shift H := D.shift B (groups D A) (read D A q)

theorem decode (j : D.Rep) (g : SlotOrbit.Fix π (D.embed j)) :
    (equivalence D A j).symm (read D A q j g) = q (D.embed j) g :=
  (equivalence D A j).symm_apply_apply _

end OrbitTable
end
end GI.LogSquared.Coordinates

