module

public import GITheory.Position.Batches.Mixed.Action
public import GITheory.Position.Batches.Mixed.Image
public import GITheory.Table.Roster
public import GIReduce.Position.Batches.Dispatch

@[expose] public section

/-!
# Cut maps and actual subgroups for numbered batches

The stabilizer of a row preserves its numbered batch. Apply the cut
observation to this stabilizer only. Its kernel projects to the actual
subgroup used on the retained complement.
-/

namespace GI.Position.Batches.Mixed.Layout

open Tables WreathAction

variable {G X L : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
  [Group L] (A : Layout G X ι) (η : L →* A.ambient)
  (p : Roster ((subsets A.action).comap η)) (i j : p.Index)

abbrev stabMap := η.comp (p.action.stabilizer i).subtype

theorem rowStable (g : p.action.stabilizer i) :
    Stable (A.stabMap η p i g).val.outer (p.atRow i) := by
  have he : p.atRow i = (subsets A.action).act (p.atRow i) (η g.val) := by
    exact (congrArg p.atRow (show p.action.act i g.val = i from g.property)).symm.trans
      (p.equivariant i g.val)
  intro x
  exact (subsets_mem A.action (p.atRow i) (η g.val) x).symm.trans (iff_of_eq
    (congrArg (fun B : Finset X => x ∈ B) he.symm))

abbrev watcher := A.observe (p.atRow i) (A.stabMap η p i) (A.rowStable η p i)

abbrev retainedGroup := A.actual (p.atRow i) (A.stabMap η p i) (A.rowStable η p i)

abbrev projection : A.retainedGroup η p i →* A.complement (p.atRow i) :=
  (A.retainedGroup η p i).subtype

theorem row_section : IsSection (A.outer η).range
    (A.outer ((A.complement (p.atRow i)).subtype.comp (A.projection η p i))).range :=
  A.position_section (p.atRow i) η _ (A.rowStable η p i)

theorem row_split (l : p.action.stabilizer i) (hl : l ∈ (A.watcher η p i).ker) :
    ∃ v : A.retainedGroup η p i, ∃ m : A.batch (p.atRow i),
      (A.projection η p i v).val * m.val = η l.val :=
  A.split_actual _ _ _ l hl

theorem row_index : (A.watcher η p i).ker.index ≤ 48 ^ (p.atRow i).card :=
  Family.cut_index p.action i p.atRow (A.watcher η p i) (A.observation_card _)

def branches (s : List L) : List (GeneratorCoset L) :=
  Family.cutBranches s p.action i j p.atRow (A.watcher η p i)

theorem branches_length [Finite L] (s : List L) (hs : listGroup s = ⊤) :
    (A.branches η p i j s).length ≤ 48 ^ (p.atRow i).card :=
  Family.cut_count s p.action i j p.atRow (A.watcher η p i) hs (A.observation_card _)

theorem trimmed_local [Finite G] (B : Finset X) (i : B) :
    Nat.card (localMap (trim A.action B) i).range ≤ Nat.card (A.locals (A.color i.val)) := by
  have h : (localMap (trim A.action B) i).range ≤ A.locals (A.color i.val) := by
    rintro _ ⟨g,rfl⟩
    exact A.local_mem g.val.val i.val
  exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

end GI.Position.Batches.Mixed.Layout
