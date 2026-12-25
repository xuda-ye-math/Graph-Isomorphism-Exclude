module

public import GIReduce.LogSquared.Positions.PrefixEqualizer

@[expose] public section

/-!
# Alignment and complement data without a product intersection oracle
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


structure AlignedInput where
  pivot : Pivot D η R x y z B J q
  gens : List (eligible D R x B)
  top : listGroup gens = ⊤
  light : Ticket D R x B → Result (remainder D η B)

abbrev Supply := Option (AlignedInput D η R x y z B J q)

def Supplies (hc : D.lifted.LocalCommutes R) : Supply D η R x y z B J q → Prop
  | none => aligners D η R x y z B J q = ∅
  | some t => ∀ i ∈ queries D R x B t.gens t.top, answers (t.light i) =
      compareAt D η R x y E z B J q t.pivot hc i.1 i.2

variable [DecidableEq G] (s : List A.ambient)

def supplyPacket : Supply D η R x y z B J q → Packet D η R x y z B J q
  | none => none
  | some t => some ⟨t.pivot,t.gens,t.top,t.light,onProduct D η R x B h s⟩

theorem supplyPacket_iff (t : Supply D η R x y z B J q) :
    Accurate D η R x y E z B J q hc (supplyPacket D η R x y z B J q h s t) ↔
      Supplies D η R x y E z B J q hc t := by
  cases t <;> rfl

end Chart

end Mixed
end GI.LogSquared.Positions
end

