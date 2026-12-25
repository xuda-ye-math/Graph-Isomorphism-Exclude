module

public import GIReduce.LogSquared.Positions.LightTotal

@[expose] public section

/-!
# Executing light requests with the width rule and no supplied replies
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

variable [DecidableEq X] [DecidableEq G] [Fintype ι] {r : ℕ}
    (h : LinearLayout A w u r p) (s : List A.ambient)
    {S : Type} [Group S] (η : S →* D.lifted.ambient) (B : Short A w u r)

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    (R : Context F D.lifted.ambient V F) (x y : V) (E : Choices D R x)
    (z : D.lifted.ambient) (J : Short A w u r) (q : GeneratorCoset S)
    (a : Pivot D η R x y z B J q) (hc : D.lifted.LocalCommutes R)
    (l : List (eligible D R x B)) (hl : listGroup l = ⊤)
    (i : Ticket D R x B) (hi : i ∈ queries D R x B l hl)
    [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F V)
open GI.FiniteAlgebra.Transport GI.Tables.Subset Coupling
attribute [local instance] vectorEq heavyVectors formEq forms

variable [Finite S] (gs : List S) (hg : listGroup gs = ⊤)

variable [Finite F] {c e : ℕ} [Fact c.Prime] [Algebra (ZMod c) F]
    (field : Basis (Fin e) (ZMod c) F)

omit [Finite F] in
theorem light_good :
    LightTree.Good w u (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi) :=
  ⟨lt_of_lt_of_le (by decide : 0 < 5) h.lower,
    (Nat.le_add_right _ _).trans (D.lifted.removed _ |>.trans h.slots),kept_width D B⟩

def lightRoot (hi : i ∈ queries D R x B l hl) :
    BoundedNode.{0} D.Base ι D.lifted.Point F (lightCap u) :=
  ⟨lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi,(light_good D h s η B R x y E z J q a hc l hl i hi b gs hg).degree.trans
    (lightCap_degree u)⟩

def runLight (hi : i ∈ queries D R x B l hl) :
    (question D η R x y E z B J q a hc i).Reply :=
  let root := lightRoot D h s η B R x y E z J q a hc l hl i b gs hg hi
  lightReturn D h s η B R x y E z J q a hc l hl i b gs hg hi
    (CoverRule.execute (LightTree.rule w u) (Operations.ofFieldBasis D.lifted.Point field)
      field (lightCap_pos u) root.val root.property)

def runTickets : Requests D η R x y E z B J q a hc l hl :=
  fun i hi => runLight D h s η B R x y E z J q a hc l hl i b gs hg field hi

end Chart

end Mixed
end GI.LogSquared.Positions
end

