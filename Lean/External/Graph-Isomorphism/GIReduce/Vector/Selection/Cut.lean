module

public import GIReduce.Position.Batches.Mixed.Reduced
public import GITheory.Vector.Selection.Map

@[expose] public section

/-!
# Equivariance at a cut

Before taking the projection, the kernel stabilizes the selected row.
The projected action agrees with the original one at every retained
position. Neither assertion requires the projection to be injective.
-/

namespace GI.Position.Batches.Mixed.Layout

open GI.Tables

variable {G X L : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X] [DecidableEq ι]
  [Group L] (A : Layout G X ι) (η : L →* A.ambient)
  (p : Roster ((subsets A.action).comap η)) (i : p.Index)

abbrev onPositions := RightAction.ofPerm (A.outer η)

abbrev intoParent : (A.watcher η p i).ker →* L :=
  (p.action.stabilizer i).subtype.comp (A.watcher η p i).ker.subtype

abbrev ontoChild : (A.watcher η p i).ker →* A.retainedGroup η p i :=
  (A.project (p.atRow i) (A.stabMap η p i) (A.rowStable η p i)).rangeRestrict

abbrev embedKept (B : Finset X) : A.kept B ↪ X := Function.Embedding.subtype _

theorem stable_row :
    Selection.Stable (A.onPositions η) (A.intoParent η p i).range (p.atRow i) := by
  rintro _ ⟨g,rfl⟩
  exact (p.equivariant i g.val.val).symm.trans
    (congrArg p.atRow (show p.action.act i g.val.val = i from g.val.property))

theorem kept_perm (g : (A.watcher η p i).ker) (x : A.kept (p.atRow i)) :
    A.outer η (A.intoParent η p i g) x.val =
      (((A.shrink (p.atRow i)).outer (A.childMap η p i) (A.ontoChild η p i g)) x).val := by
  change (A.stabMap η p i g.val).val.outer x.val =
    (A.stabMap η p i g.val *
      (A.part (p.atRow i) (A.stabMap η p i) (A.rowStable η p i) g).val⁻¹).val.outer x.val
  rw [A.remaining_eq]
  exact (clip_in (A.rowStable η p i g.val).compl
    (Finset.mem_compl.mpr ((A.mem_kept _ _).mp x.property).1)).1.symm

theorem kept_agrees (g : (A.watcher η p i).ker) :
    Selection.Agrees (A.onPositions η)
      ((A.shrink (p.atRow i)).onPositions (A.childMap η p i))
      (A.embedKept (p.atRow i)) (A.intoParent η p i g) (A.ontoChild η p i g) := by
  intro x
  have h := A.kept_perm η p i g⁻¹ x
  rw [map_inv,map_inv,map_inv,map_inv] at h
  exact h

end GI.Position.Batches.Mixed.Layout
