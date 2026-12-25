module

public import GIReduce.LogSquared.Positions.PrefixPacket

@[expose] public section

/-!
# The scalar node from the actual span and light replies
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
    (packets : ∀ t : D.subgroup s, ∀ B J : Short A w u r, ∀ q,
      Packet D (namedMap D (D.subgroup s).subtype) (D.context M) x y t.val B J q)
    (inner : ∀ q : Coupling.Pair D.lifted.ambient, q.Reply)
    (f : ∀ q : Coupling.Pair (naming D (D.subgroup s).subtype), q.Reply)
    (service : LinearReplies D (namedMap D (D.subgroup s).subtype) (named D (D.subgroup s).subtype)
      (F := F) (V := V)
      ((D.subgroup s).subtype_injective.comp (naming D (D.subgroup s).subtype).subtype_injective)
      h main)


def inputs : Pieces D (D.subgroup s).subtype (D.context M) x y r :=
  fun t B J q => compute D (namedMap D (D.subgroup s).subtype) (D.context M) x y
    t.val B J q (packets t B J q)

def Admissible : Prop :=
  let η := (D.subgroup s).subtype
  let l := initial D η (D.presentation h s).actual (D.presentation h s).actual_top h.slots
  ∀ t ∈ nameReps D η (D.presentation h s).actual, ∀ B J,
    ∀ q ∈ sections D (namedMap D η) B J l,
      Accurate D (namedMap D η) (D.context M) x y E t.val B J q
        (D.pulled M).disjoint (packets t B J q)

theorem inputs_ready (hp : Admissible D M h s x y E packets) :
    Prepared D (D.subgroup s).subtype (D.context M) x y E (D.subgroup s).subtype_injective
      h (D.presentation h s).actual (D.presentation h s).actual_top
      (inputs D M s x y packets) := by
  intro t ht B J q hq
  exact compute_valid D (namedMap D (D.subgroup s).subtype) (D.context M) x y E t.val B J q
    (D.pulled M).disjoint h (packets t B J q) (hp t ht B J q hq)

def fromLight [Finite F] (hp : Admissible D M h s x y E packets) :
    (D.node M h s b x y).Result :=
  fromProducts D M h main s b x y E (inputs D M s x y packets) inner f service
    (inputs_ready D M h s x y E packets hp)

end Chart

end Mixed
end GI.LogSquared.Positions
end

