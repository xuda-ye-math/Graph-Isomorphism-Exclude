module

public import GIReduce.LogSquared.Positions.ChartOptional

@[expose] public section

/-!
# Restore the full mixed answer from compatible table replies and solvable requests
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient)

open GI.FiniteAlgebra.Transport MulOpposite
attribute [local instance] vectorEq heavyVectors formEq forms pointType

variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η)
    (h : LinearLayout A w u r p) (main : CFSG)
    {n m : ℕ} (b : Basis (Fin n) F V) (a : Basis (Fin m) F C)

variable (s : List S) (reply : S → Option (GeneratorCoset (naming D η)))
    (service : LinearReplies D (namedMap D η) (named D η) (F := F) (V := V)
      (hi.comp (naming D η).subtype_injective) h main)

def oneBranch (t : S) :=
  optional D (namedMap D η) (named D η) R x y (η t)
    (hi.comp (naming D η).subtype_injective) h main b a service (reply t)

def run :=
  let L := domain D η hi
  retain L.ρ L.points (combine D η s (oneBranch D η R x y hi h main b a reply service))

def Good (r : ℕ) : Prop :=
  ∀ t ∈ nameReps D η s, answers (reply t) = Matches (permute D (namedMap D η) r)
    (grid D (namedMap D η) R x y E (η t) r)

theorem run_exact [Finite F] (hd : D.lifted.LocalCommutes R) (hs : listGroup s = ⊤)
    (hr : Good D η R x y E (r := r) s reply) :
    answers (run D η R x y hi h main b a s reply service) = mixedSet (R.action.comap η) C x y := by
  have : Finite S := Finite.of_injective _ hi
  let L := domain D η hi
  rw [run,retain_correct L.ρ L.points L.faithful L.covers]
  refine combine_exact D η R x y s _ hs h.slots a ?_
  intro t ht
  exact optional_exact D (namedMap D η) (named D η) R x y E (η t)
    (hi.comp (naming D η).subtype_injective) h main b a service hd (hr t ht)

theorem run_short {v : GeneratorCoset S}
    (hv : run D η R x y hi h main b a s reply service = some v) :
    v.generators.length ≤ Nat.card D.lifted.Point ^ 2 := by
  let L := domain D η hi
  obtain ⟨c,_,rfl⟩ := Option.map_eq_some_iff.mp hv
  rw [pow_two]
  exact (GI.Sift.fastCompress_correct _ L.faithful _ L.covers c.generators).2

end Chart

end Mixed
end GI.LogSquared.Positions
end

