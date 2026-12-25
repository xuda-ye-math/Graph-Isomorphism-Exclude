module

public import GIReduce.LogSquared.Positions.PrefixSupply
public import GIReduce.LogSquared.Positions.PrefixTotal

@[expose] public section

/-!
# Solving all intersections internally in the actual scalar node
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

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] [DecidableEq G] [Fintype ι]
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (M : LineModel A F V) {r n : ℕ} (h : LinearLayout A w u r p) (main : CFSG)
    (s : List A.ambient) (b : Basis (Fin n) F V) (x y : V)
    (E : Choices D (D.context M) x)
    (supplies : ∀ t : D.subgroup s, ∀ B J : Short A w u r, ∀ q,
      Supply D (namedMap D (D.subgroup s).subtype) (D.context M) x y t.val B J q)
    (service : LinearReplies D (namedMap D (D.subgroup s).subtype) (named D (D.subgroup s).subtype)
      (F := F) (V := V)
      ((D.subgroup s).subtype_injective.comp (naming D (D.subgroup s).subtype).subtype_injective)
      h main)


def installed (t : D.subgroup s) (B J : Short A w u r) (q : GeneratorCoset
    (naming D (D.subgroup s).subtype)) :=
  supplyPacket D (namedMap D (D.subgroup s).subtype) (D.context M) x y t.val B J q
    h s (supplies t B J q)

def Provided : Prop :=
  let η := (D.subgroup s).subtype
  let l := initial D η (D.presentation h s).actual (D.presentation h s).actual_top h.slots
  ∀ t ∈ nameReps D η (D.presentation h s).actual, ∀ B J,
    ∀ q ∈ sections D (namedMap D η) B J l,
      Supplies D (namedMap D η) (D.context M) x y E t.val B J q
        (D.pulled M).disjoint (supplies t B J q)

theorem installed_correct (hp : Provided D M h s x y E supplies) :
    Admissible D M h s x y E (installed D M h s x y supplies) := by
  intro t ht B J q hq
  exact (supplyPacket_iff D (namedMap D (D.subgroup s).subtype) (D.context M) x y E
    t.val B J q (D.pulled M).disjoint h s (supplies t B J q)).mpr (hp t ht B J q hq)

def scalarNode [Finite F] (hp : Provided D M h s x y E supplies) :
    (D.node M h s b x y).Result :=
  fromLight D M h main s b x y E (installed D M h s x y supplies) (onAmbient D h s)
    (namesIntersection D h s) service (installed_correct D M h s x y E supplies hp)

end Chart

end Mixed
end GI.LogSquared.Positions
end

