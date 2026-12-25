module

public import GIReduce.LogSquared.Positions.ChartTest

@[expose] public section

/-!
# Bounded lists of all right row cosets and their Schreier generators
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

attribute [local instance] vectorEq heavyVectors formEq forms pointType
variable [Fintype ι] [DecidableEq S] (hi : Function.Injective η) (l : List S)
    (hl : listGroup l = ⊤)

variable {r : ℕ} (h : LinearLayout A w u r p) (v : (heavy D η fixedNames).Frame)
    (i : Option (Heavy A w u))

def rowCap (u r : ℕ) := 2^(5*r^2 + extra*(r^2+(u+2)))

def rowTails (r : ℕ) :=
  tails (testRow (heavy D η fixedNames) (light D η) v i)
    (checkRow D η fixedNames hi l v i) (checkRow_iff D η fixedNames hi l hl v i)
    l (rowCap u r)

def rowGens (r : ℕ) :=
  smallGenerators (testRow (heavy D η fixedNames) (light D η) v i)
    (checkRow D η fixedNames hi l v i) (checkRow_iff D η fixedNames hi l hl v i)
    l (rowCap u r)

include h in
theorem row_output {B : Finset (Light A w u)} (hc : B.card ≤ limit r (level u))
    (hm : ∀ g, η g ∈ batch D B) (hv : (heavy D η fixedNames).length v ≤ 4*r) :
    let ts := rowTails D η fixedNames hi l hl v i r
    let gs := rowGens D η fixedNames hi l hl v i r
    RightCosets.Output (testRow (heavy D η fixedNames) (light D η) v i) ts gs ∧
      ts.length ≤ rowCap u r ∧ gs.length ≤ rowCap u r * (2*l.length) := by
  have : Finite S := Finite.of_injective _ hi
  have he := index D η fixedNames B hm h hc v hv i
  let a := checkRow D η fixedNames hi l v i
  have ok := checkRow_iff D η fixedNames hi l hl v i
  exact ⟨RightCosets.output _ a ok l (rowCap u r) hl he,
    (tails_spec _ a ok l (rowCap u r) hl he).1,
    (smallGenerators_spec _ a ok l (rowCap u r) hl he).2⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

