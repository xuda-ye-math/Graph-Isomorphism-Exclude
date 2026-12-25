module

public import GITheory.Position.Batches.Ordinary.Product
public import GIReduce.Position.Batches.Ordinary.Projections
public import GIReduce.Position.Batches.Mixed.Transport

@[expose] public section

/-!
# Preparing the alternating-product input on its original domain

The supplied product generators give both lists of the recursive
presentation. The faithful domain is the letter set itself. All
multiplication and coordinate changes take place in the given field.
-/

noncomputable section

namespace GI.Position.Batches.Ordinary.Letters

open GI.FiniteAlgebra Module Mixed WreathAction Primitive

universe u
variable {X ι : Type} [Fintype X] [DecidableEq X] [DecidableEq ι]
  (A : Letters X ι)

def letterAction := RightAction.ofPerm ((Wreath.projection Unit X).comp A.layout.action)

theorem faithful : Function.Injective A.letterAction.toPerm := by
  rw [letterAction,RightAction.toPerm_ofPerm]
  exact fun _ _ h => Subtype.ext (Wreath.ext (Subsingleton.elim _ _) h)

instance finiteProduct : Finite A.Product := Finite.of_injective A.combine A.equiv.injective

structure Input (A : Letters X ι) where
  letters : List X
  complete : ∀ x, x ∈ letters
  distinct : letters.Nodup
  generators : List A.Product
  generated : listGroup generators = ⊤

namespace Input

variable {A} (R : Input A)

def domain : Domain A.layout.action X where
  action := A.letterAction
  injective := A.faithful
  anchor x := x
  exact x := by
    ext g
    change g ∈ idle A.layout.action x ↔ _
    rw [idle_iff,RightAction.mem_stabilizer]
    change g.val.outer x = x ∧ g.val.base x = 1 ↔ g.val.outer⁻¹ x = x
    exact ⟨fun h => Equiv.Perm.inv_eq_iff_eq.mpr h.1.symm,fun h =>
      ⟨(Equiv.Perm.inv_eq_iff_eq.mp h).symm,Subsingleton.elim _ _⟩⟩
  points := R.letters
  complete := R.complete

def presentation (t : ℕ) : Presentation A.layout A.combine X t where
  domain := R.domain
  positions := R.letters
  complete := R.complete
  distinct := R.distinct
  ambient := R.generators.map A.combine
  ambient_top := by
    rw [listGroup_map,R.generated,Subgroup.map_top_of_surjective _ A.equiv.surjective]
  actual := R.generators
  actual_top := R.generated
  injective := A.equiv.injective
  sizes _ := by
    change Nat.card (⊥ : Subgroup Unit) ≤ _
    rw [Subgroup.card_bot]
    exact Nat.pow_pos (by decide)

variable {F : Type*} {V : Type u} [Field F] [AddCommGroup V] [Module F V] [DecidableEq F]
  (ρ : ProjectiveRight F A.Product V) {n r : ℕ}
  (b : Basis (Fin n) F V) (xs ys : Fin r → List V)

def node : Node.{u} Unit ι X F (height (max 1 (Fintype.card X))) where
  X := X
  A := A.layout
  L := A.Product
  η := A.combine
  R := R.presentation _
  V := Bundle F V r
  C := Bundle F V r
  D := context (ρ.comap A.factors) r
  hc := A.commutes _
  x := pack b xs
  y := pack b ys
  n := r*(n*n)
  m := r*(n*n)
  b := bundleBasis r b
  a := bundleBasis r b

theorem degree : (R.node ρ b xs ys).degree = Fintype.card X := rfl

theorem dimensions :
    (R.node ρ b xs ys).n = r*(n*n) ∧ (R.node ρ b xs ys).m = r*(n*n) := ⟨rfl,rfl⟩

theorem node_set : (R.node ρ b xs ys).solutions = ordinarySet ρ xs ys := by
  apply Set.ext
  intro (g : A.Product)
  change A.factors (A.combine g) ∈ mixedSet (diagonal ρ r) (Bundle F V r) (pack b xs)
    (pack b ys) ↔ g ∈ ordinarySet ρ xs ys
  rw [A.factors_combine,ordinary_iff]

end Input
end GI.Position.Batches.Ordinary.Letters
