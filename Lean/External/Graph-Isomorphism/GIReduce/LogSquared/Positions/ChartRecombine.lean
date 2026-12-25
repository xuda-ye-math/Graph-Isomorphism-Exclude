module

public import GIReduce.LogSquared.Positions.ChartCouple
public import GIReduce.LogSquared.Positions.ChartMarks
public import GITheory.Position.Batches.Recombination

@[expose] public section

/-!
# Recombining the actual marked tests with one common unit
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
    (B J : Short A w u r) (q : GeneratorCoset S)

open Coupling GI.FiniteAlgebra.Transport
variable (a : Pivot D η R x y z B J q)

abbrev marked (t : (globalHeavy D).Frame × Option (Heavy A w u)) :=
  localRow D R B.val (spaceAt D R x B) t.1 t.2

def passesMark (g : eligible D R x B) (v : remainder D η B)
    (t : (globalHeavy D).Frame × Option (Heavy A w u)) : Prop :=
  (E B.val).passes (source D R x B.val) (destination D η R x y z B J q a)
    g v.val.val ((E B.val).testAlgebra (marked D R x B t))

theorem recombine (hc : D.lifted.LocalCommutes R)
    (g : eligible D R x B) (v : remainder D η B) :
    success D η R x y E z B J q a g v ↔
      ∀ t ∈ marks D r, passesMark D η R x y E z B J q a g v t := by
  let T := rows (localHeavy D R B.val (spaceAt D R x B))
    (localLight D R B.val (spaceAt D R x B)) r
  have hn : T.Nonempty := ⟨marked D R x B (([],[]),none), ([],[]),Nat.zero_le _,none,rfl⟩
  have he (w : RowEnd F (spaceAt D R x B)) :
      w ∈ tests D R x E B ↔ ∀ L ∈ T, w ∈ (E B.val).testAlgebra L := by
    constructor
    · exact fun h L hL => Entry.test_le (E B.val)
        (heavy D (batch D B.val).subtype (names D B.val))
        (light D (batch D B.val).subtype) r L hL h
    · intro h
      have hb : Algebra.adjoin F ({w} : Set (RowEnd F (spaceAt D R x B))) ≤
          tests D R x E B := le_iInf₂ fun L hL =>
        Algebra.adjoin_le (Set.singleton_subset_iff.mpr (h L hL))
      exact hb (Algebra.subset_adjoin (Set.mem_singleton _))
  refine ((E B.val).recombine (source D R x B.val) (destination D η R x y z B J q a)
    g v.val.val (Y := side D B) rfl (commute D R hc B.val) T hn (tests D R x E B) he).trans ?_
  constructor
  · rintro h ⟨t,i⟩ ht
    exact h _ ⟨t,(marks_iff D r t i).mp ht,i,rfl⟩
  · rintro h _ ⟨t,ht,i,rfl⟩
    exact h (t,i) ((marks_iff D r t i).mpr ht)

end Chart

end Mixed
end GI.LogSquared.Positions
end

