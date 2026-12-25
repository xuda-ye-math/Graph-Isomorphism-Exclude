module

public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.Sample
public import GIReduce.Auxiliary.SingleExponential.Components.Synchronization.Arrows.BridgeDerived
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Movement

@[expose] public section

/-!
# Choice of the relaxation on a transitive family of leaves

Use the radical when it is nonzero. Otherwise the search in the commutant
at the first child produces a small space. The action on this child is
restricted to its stabilizer and then to the derived subgroup without
ever changing the original faithful representation on the letters.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Operators
open GI.Auxiliary.SingleExponential.Components.Covering
open GI.Position.Batches Ideals Aggregate Module SmallRoot

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [Ring W]
    [Algebra (ZMod p) W] [Finite W] [Fintype X] [DecidableEq X]
    {P R : Family (ZMod p) G W} {x y : W} {d : Hand}
    (A : Demand P R x y d) [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)]
    (lin : A.Linear) {n : ℕ} (b : Basis (Fin n) (ZMod p) (Corner (A.c A.first)))
    (D : Tables.Subset.Domain X) (π : G →* Equiv.Perm X) (inj : Function.Injective π)
    (u : G →* Equiv.Perm (Fin (Fintype.card X))) (hu : Function.Injective u)
    (l : List G) (hl : listGroup l = ⊤)

abbrev home := A.action.stabilizer A.first

abbrev smallAction :=
  (π.comp (home A).subtype).comp (commutator (home A)).subtype

omit [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] [Fintype X] [DecidableEq X] in
include inj in
theorem smallFaithful : Function.Injective (smallAction A π) :=
  (inj.comp (home A).subtype_injective).comp (commutator (home A)).subtype_injective

abbrev homeList := Movement.gens A.action l hl A.first

omit [∀ i : (vertex P R d).Center, IsSimpleRing (Corner i)] in
theorem homeTop : listGroup (homeList A l hl) = ⊤ := Movement.gens_top _ _ _ _

variable [Finite G]

def localSeed (zero : Ring.jacobson (A.rules.K A.first) = ⊥) :
    Seed A A.first (Fintype.card X) := by
  have : IsSemisimpleRing (A.rules.K A.first) := semisimple_of_jacobson A zero A.first
  let E := A.rules.K A.first
  let v := u.comp (home A).subtype
  have hv := hu.comp (home A).subtype_injective
  let a := derivedAction A.rules A.first
  let z := sample b E (lin A.first) (A.rules.proper A.first) D (smallAction A π)
    (smallFaithful A π inj) a
  exact makeSeed A A.first z
    (sample_outside b E (lin A.first) (A.rules.proper A.first) D (smallAction A π)
      (smallFaithful A π inj) a)
    (sample_rank b E (lin A.first) (A.rules.proper A.first) D (smallAction A π)
      (smallFaithful A π inj) a)
    (Derived.reps (Fintype.card X) (homeList A l hl))
    (Derived.length_le v hv _ (homeTop A l hl))
    (Derived.covers v hv _ (homeTop A l hl))

def pencils (zero : Ring.jacobson (A.rules.K A.first) = ⊥) : Pencils A (Fintype.card X) :=
  (localSeed A lin b D π inj u hu l hl zero).spread
    (Movement.representative A.action A.trans l hl A.first)
    (Movement.moves A.action A.trans l hl A.first)

def choose : Relaxation A (Fintype.card X) := by
  classical
  exact if h : Ring.jacobson (A.rules.K A.first) = ⊥ then
    .pencil (pencils A lin b D π inj u hu l hl h)
  else .radical h (radicalAlgebra_ne_top_all A h)

end GI.Auxiliary.SingleExponential.Components.Synchronization.Arrows
