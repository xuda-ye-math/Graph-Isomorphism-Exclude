module

public import GIReduce.LogSquared.Positions.LightDomain

@[expose] public section

/-!
# Recovering the ambient context before restricting to the projected group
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

def onSide : Context F (side D B) (spaceAt D R x B) (coefficient D R x E B i.1) :=
  (E B.val).child (Y := side D B) (x := source D R x B.val) rfl
    (commute D R hc B.val) (marked D R x B i.1)

def onLight := (onSide D B R x E hc i).pullback
  (D.lifted.retainedEquiv (region B.val)).symm.toMonoidHom

omit [DecidableEq G] [Fintype ι] [DecidableEq F] in
theorem onLight_local : (residual D B).LocalCommutes (onLight D B R x E hc i) :=
  D.lifted.inherit_local (region B.val) R (x := source D R x B.val) rfl
    (onSide D B R x E hc i) hc rfl

omit [DecidableEq G] [Fintype ι] [DecidableEq F] in
theorem onLight_exact :
    let Q := question D η R x y E z B J q a hc i
    mixedSet ((onLight D B R x E hc i).action.comap (inclusion D η B))
      (coefficient D R x E B i.1) Q.source Q.target = Q.solutions := by
  ext g
  change (∃ f, (onSide D B R x E hc i).move
    ((D.lifted.retainedEquiv (region B.val)).symm (inclusion D η B g)) f
    (question D η R x y E z B J q a hc i).source = _) ↔ _
  rw [show (D.lifted.retainedEquiv (region B.val)).symm (inclusion D η B g) =
    outside D η B g from (D.lifted.retainedEquiv _).symm_apply_apply _]
  rfl

end Chart

end Mixed
end GI.LogSquared.Positions
end

