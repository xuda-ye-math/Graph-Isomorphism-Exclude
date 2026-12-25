module

public import GIReduce.LogSquared.Positions.PrefixNode
public import GIReduce.Position.Equalizer.Intersect

@[expose] public section

/-!
# Using the original anchor domain for all three scalar intersection services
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


attribute [local instance] Atlas.rightModule Atlas.rightTower ambientEq
variable [Fintype ι] {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) {r : ℕ}
    (x y : V) (E : Choices D R x) (z : D.lifted.ambient)
    (B J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤) (h : LinearLayout A w u r p)
    (t : (globalHeavy D).Frame × Option (Heavy A w u))

open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms pointType


omit [Fintype ι] in
theorem together_injective : Function.Injective (togetherMap D η R x B) := by
  rintro ⟨g,v⟩ ⟨g',v'⟩ he
  have hh := D.lifted.unique (region B.val) (v := v.val) (u := v'.val)
    (m := ⟨g.val,g.property.1.1⟩) (n := ⟨g'.val,g'.property.1.1⟩) he
  have heq : g.val = g'.val := congrArg (fun t : D.lifted.batch (region B.val) => t.val) hh.2
  have hv : v = v' := Subtype.ext hh.1
  exact Prod.ext (show g = g' from Subtype.ext heq) hv

variable [DecidableEq G] (s : List A.ambient)

def intersections (hi : Function.Injective η) (k : Pair S) : k.Reply :=
  let d := (D.presentation h s).domain.restrict η hi
  let _ : DecidableEq S := hi.decidableEq
  Equalizer.solve d (D.presentation h s).positionsDomain k
    (D.lifted.ambient.subtype_injective.comp hi)

def onProduct (k : Pair (productPair D η R x B)) : k.Reply :=
  intersections D (togetherMap D η R x B) h s (together_injective D η R x B) k

def onAmbient (k : Pair D.lifted.ambient) : k.Reply :=
  Equalizer.solve (D.presentation h s).domain (D.presentation h s).positionsDomain k
    D.lifted.ambient.subtype_injective

def namesIntersection (k : Pair (naming D (D.subgroup s).subtype)) : k.Reply :=
  intersections D (namedMap D (D.subgroup s).subtype) h s
    ((D.subgroup s).subtype_injective.comp (naming D (D.subgroup s).subtype).subtype_injective) k

end Chart

end Mixed
end GI.LogSquared.Positions
end

