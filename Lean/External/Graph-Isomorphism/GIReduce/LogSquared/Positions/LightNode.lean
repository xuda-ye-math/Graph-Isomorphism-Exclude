module

public import GIReduce.LogSquared.Positions.LightBases

@[expose] public section

/-!
# A compressed mixed node for every reached ticket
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

def lightNode (hi : i ∈ queries D R x B l hl) :
    Node.{0} D.Base ι D.lifted.Point F (lightCap u) where
  X := keptLight D B
  A := residual D B
  L := remainder D η B
  η := inclusion D η B
  R := (lightData D h s η B gs hg).compress
  V := spaceAt D R x B
  C := coefficient D R x E B i.1
  D := onLight D B R x E hc i
  hc := onLight_local D B R x E hc i
  x := (question D η R x y E z B J q a hc i).source
  y := (question D η R x y E z B J q a hc i).target
  n := (keptRows D h s B R x b).length
  m := (testRows D h s B R x E l hl i b).length
  b := keptBasis D h s B R x b
  a := testBasis D h s B R x E l hl i b hi

theorem lightNode_size :
    let N := (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi)
    N.degree + (region B.val).card ≤ u ∧ N.n ≤ n ∧ N.m ≤ N.n^2 ∧
    N.R.ambient.length ≤ Nat.card D.lifted.Point * Nat.card D.lifted.Point ∧
    N.R.actual.length ≤ Nat.card D.lifted.Point * Nat.card D.lifted.Point :=
  ⟨(D.lifted.removed _).trans h.slots,(keptRows_spec D h s B R x b).1,
    testRows_count D h s B R x E l hl i hi b,(lightData D h s η B gs hg).compressed⟩

def lightReturn (hi : i ∈ queries D R x B l hl)
    (ans : (lightNode D h s η B R x y E z J q a hc l hl i b gs hg hi).Result) :
    (question D η R x y E z B J q a hc i).Reply where
  answer := ans.answer
  sound := ans.sound.trans (onLight_exact D η B R x y E z J q a hc i)
  short := ans.short

end Chart

end Mixed
end GI.LogSquared.Positions
end

