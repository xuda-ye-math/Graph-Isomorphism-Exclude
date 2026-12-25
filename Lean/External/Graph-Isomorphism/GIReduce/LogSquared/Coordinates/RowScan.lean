module

public import GIReduce.LogSquared.Coordinates.RowExpense
public import GIReduce.LogSquared.Coordinates.WholeTest
public import GIReduce.Position.Batches.SubgroupScan

@[expose] public section

/-!
# Searching right cosets without discarding correlations
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open GI.Position.Batches

variable [Fintype (Whole C c main O)]

def test (g : R.group) : Bool :=
  if h : R.membership g then
    allChecks C O c main R.projection ⟨g,(R.membership_iff g).mp h⟩
  else false

theorem test_iff (g : R.group) : R.test c main O g = true ↔ g ∈ R.limit c main O := by
  rw [test,R.limit_mem]
  split
  · rename_i h
    rw [allChecks_iff]
    exact ⟨fun hg => ⟨_,hg⟩,fun ⟨_,hg⟩ => hg⟩
  · rename_i h
    exact iff_of_false (by decide) fun ⟨hg,_⟩ => h ((R.membership_iff g).mpr hg)

variable (s : List R.group) (cap : ℕ)

def reps := tails (R.limit c main O) (R.test c main O) (R.test_iff c main O) s cap

def gens := smallGenerators (R.limit c main O) (R.test c main O) (R.test_iff c main O) s cap

theorem scan (hs : listGroup s = ⊤) (hc : (R.limit c main O).index ≤ cap) :
    (R.reps c main O s cap).length ≤ cap ∧
    Covers (R.limit c main O) (R.reps c main O s cap) ∧
    listGroup (R.gens c main O s cap) = R.limit c main O ∧
    (R.gens c main O s cap).length ≤ cap * (2*s.length) := by
  have h := tails_spec (R.limit c main O) (R.test c main O) (R.test_iff c main O) s cap hs hc
  exact ⟨h.1,h.2,smallGenerators_spec _ (R.test c main O) (R.test_iff c main O) s cap hs hc⟩
end Row

end Native
end

end GI.LogSquared.Coordinates

