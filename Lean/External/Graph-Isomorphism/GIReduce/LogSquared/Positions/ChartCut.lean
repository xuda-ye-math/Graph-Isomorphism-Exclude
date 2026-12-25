module

public import GIReduce.LogSquared.Positions.ChartLeft
public import GIReduce.Position.Batches.Mixed.Generators

@[expose] public section

/-!
# The observation kernel for a complete heavy batch and its actual light projection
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

variable {r : ℕ} (B J : Short A w u r)

abbrev stabilizer := (permute D η r).stabilizer B
abbrev onBatch := η.comp (stabilizer D η B).subtype

theorem stable (g : stabilizer D η B) :
    Stable (onBatch D η B g).val.outer (region B.val) := by
  have he := move_region D η r B g.val
  rw [show (permute D η r).act B g.val = B from g.property] at he
  intro x
  exact (subsets_mem D.lifted.action (region B.val) (η g.val) x).symm.trans
    (iff_of_eq (congrArg (fun L : Finset X => x ∈ L) he))

abbrev watch := D.lifted.observe (region B.val) (onBatch D η B) (stable D η B)
abbrev projected := D.lifted.project (region B.val) (onBatch D η B) (stable D η B)
abbrev remainder := (projected D η B).range
abbrev side := D.lifted.complement (region B.val)
abbrev outside := (remainder D η B).subtype

theorem complement_named (v : side D B) : v.val ∈ Main D := by
  apply Subgroup.mem_iInf.mpr
  intro i
  have hb : i.val ∈ region B.val := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,fun h => False.elim (not_lt_of_ge i.property h)⟩
  exact ((lock_iff _).mp (D.lifted.complement_le _ v.property) i.val hb).1

include fixedNames in
theorem split (g : stabilizer D η B) (hg : g ∈ (watch D η B).ker) :
    ∃ v : remainder D η B, ∃ m : batch D B.val, v.val.val * m.val = η g.val := by
  obtain ⟨v,m,he⟩ := D.lifted.split_actual (region B.val) (onBatch D η B) (stable D η B) g hg
  have hn : onBatch D η B g ∈ Main D := Subgroup.mem_iInf.mpr (fixedNames g.val)
  have hm : m.val ∈ Main D := by
    rw [← he] at hn
    exact ((Main D).mul_mem_cancel_left (complement_named D B v.val)).mp hn
  exact ⟨v,⟨m.val,m.property,hm⟩,he⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

