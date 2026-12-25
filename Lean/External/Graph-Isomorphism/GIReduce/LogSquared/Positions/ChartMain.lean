module

public import GIReduce.LogSquared.Positions.ChartLine
public import GITheory.LogSquared.Positions.LockedMove
public import GITheory.Position.Batches.Compatible

@[expose] public section

/-!
# Rows of each span stabilizer are restrictions from the heavy-name stabilizer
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

abbrev Main := ⨅ i : Heavy A w u, WreathAction.fixed D.lifted.action i.val

theorem main_names (z : Main D) (i : Heavy A w u) : z.val.val.outer i.val = i.val :=
  Subgroup.mem_iInf.mp z.property i

abbrev globalHeavy := heavy D (Main D).subtype (main_names D)
abbrev globalLight := light D (Main D).subtype

variable (B : Finset (Light A w u)) (U : Submodule F V)

def embed : R.batchGroup (batch D B) U →* Main D :=
  Subgroup.inclusion (fun _ h => h.1.2)

abbrev localHeavy :=
  (heavy D (batch D B).subtype (names D B)).onGroup (Entry.inclusion R (batch D B) U)

abbrev localLight :=
  (light D (batch D B).subtype).comp (Entry.inclusion R (batch D B) U)

abbrev localRow (x : (globalHeavy D).Frame) (i : Option (Heavy A w u)) :=
  testRow (localHeavy D R B U) (localLight D R B U) x i

theorem local_iff (g : R.batchGroup (batch D B) U)
    (x : (globalHeavy D).Frame) (i : Option (Heavy A w u)) :
    g ∈ localRow D R B U x i ↔
      embed D R B U g ∈ testRow (globalHeavy D) (globalLight D) x i := by
  have he : g ∈ (localHeavy D R B U).row x ↔ embed D R B U g ∈ (globalHeavy D).row x := by
    simp only [Named.row,Subgroup.mem_iInf]
    rfl
  cases i with
  | none => exact and_congr_left' he
  | some i => exact and_congr_left' (and_congr_left' he)

end Chart

end Mixed
end GI.LogSquared.Positions
end

