module

public import GIReduce.Algebra.Finite.EncodedFlag
public import GITheory.Group.Maps.Normal
public import Mathlib.GroupTheory.Solvable

@[expose] public section

/-!
# A solvable linear subspace request

The request includes both the genuine linear action and a faithful
permutation domain with a complete generator list. A successful answer
must present every solution, with a quadratic bound on its generators.
A direct orbit procedure verifies that the reply type is inhabited. Its
cap can be exponential, so this alone gives no polynomial time bound.
-/

noncomputable section

namespace GI.FiniteAlgebra.Transport

open Module

structure LinearQuestion (F H V P : Type*) [Field F] [Group H] [AddCommGroup V]
    [Module F V] [Fintype P] where
  solvable : Group.IsSolvable H
  generators : List H
  generated : listGroup generators = ⊤
  faithful : RightAction H P
  injective : Function.Injective faithful.toPerm
  points : List P
  complete : ∀ p, p ∈ points
  dimension : ℕ
  basis : Basis (Fin dimension) F V
  action : LinearRight F H V
  source : List V
  target : List V

namespace LinearQuestion

variable {F H V P : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
    (q : LinearQuestion F H V P)

def solutions : Set H :=
  {g | q.action.subspaces.act (rowSpan F q.source) g = rowSpan F q.target}

structure Reply where
  answer : Option (GeneratorCoset H)
  correct : answers answer = q.solutions
  short : ∀ b, answer = some b → b.generators.length ≤ Nat.card P * Nat.card P

variable [DecidableEq H] [DecidableEq P]

def compress (a : Option (GeneratorCoset H)) : Option (GeneratorCoset H) :=
  a.map fun b => ⟨compressWith (Sift.fastMember q.faithful q.points) b.generators,b.rep⟩

def replyOfExact (a : Option (GeneratorCoset H)) (ha : answers a = q.solutions) :
    q.Reply where
  answer := q.compress a
  correct := by
    rw [← ha]
    cases a with
    | none => rfl
    | some b =>
      change RightSet (listGroup (compressWith (Sift.fastMember q.faithful q.points)
        b.generators)) b.rep = RightSet (listGroup b.generators) b.rep
      rw [(Sift.fastCompress_correct _ q.injective _ q.complete _).1]
  short b hb := by
    obtain ⟨x,_,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact (Sift.fastCompress_correct _ q.injective _ q.complete x.generators).2

open RowSpace

def cap (P : Type*) [Fintype P] := 2 ^ (Fintype.card P * Fintype.card P)

omit [DecidableEq P] [DecidableEq H] in
theorem orbit_small : Small (RowSpace.action q.action) (cap P) (listGroup q.generators)
    (ofRows F q.source) := by
  classical
  let : Finite H := Finite.of_injective q.faithful.toPerm q.injective
  let := Fintype.ofFinite H
  let f := (RowSpace.action q.action).act (ofRows F q.source)
  intro s hs
  have ht : s ⊆ Finset.univ.image f := by
    intro y hy
    obtain ⟨g,_,he⟩ := hs y hy
    exact Finset.mem_image.mpr ⟨g,Finset.mem_univ _,he⟩
  refine ((Finset.card_le_card ht).trans Finset.card_image_le).trans ?_
  rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
  simpa only [cap, Nat.card_eq_fintype_card] using card_le_degree_pow _ q.injective

variable [DecidableEq F]

def direct : Option (GeneratorCoset H) :=
  let := q.basis.equivFun.injective.decidableEq
  let := equality (Coordinates.fromBasis q.basis)
  refinePoint (RowSpace.action q.action) q.faithful q.points (cap P) ⟨q.generators,1⟩
    (ofRows F q.source,ofRows F q.target)

theorem direct_correct : answers q.direct = q.solutions := by
  let := q.basis.equivFun.injective.decidableEq
  let := equality (Coordinates.fromBasis q.basis)
  have h := (refinePoint_correct (RowSpace.action q.action) q.faithful q.points (cap P)
    q.injective q.complete ⟨q.generators,1⟩ (ofRows F q.source,ofRows F q.target) q.orbit_small).1
  ext g
  rw [direct, h]
  change g ∈ RightSet (listGroup q.generators) 1 ∧
    translate q.action g (ofRows F q.source) = ofRows F q.target ↔ _
  rw [q.generated, mem_rightSet, and_iff_right (Subgroup.mem_top _), ← span_injective.eq_iff,
    translate_span]
  rfl

def directReply : q.Reply := q.replyOfExact q.direct q.direct_correct

end LinearQuestion

end GI.FiniteAlgebra.Transport
