module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Attachment
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Action

@[expose] public section

/-!
# The physical meaning of a label in a synchronized attachment

The same orbit position identifies a saved coset, a column in the projected
table and a whole row in the enlarged comparison. In particular, the two
permutations of every transmitted generator agree on the appended top.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Abelian.Types.Projection.Rows GI.Vector.Homogeneous.Relative

variable {d e : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    (a : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment R t e)

abbrev ordinal (i : a.labels) : Fin (Fintype.card a.labels) := AttachmentOrder.number i

theorem ordinal_val (i : a.labels) : (ordinal a i).val = label a i := label_number a i

theorem ordinal_get (i : a.labels) :
    (labels a).get ((ordinal a i).cast (AttachmentOrder.length (I := a.labels)).symm) = i :=
  AttachmentOrder.read i

theorem top_index (i : a.labels) :
    (blockNumbering a.parent.top a.labels (.inr i)).val = a.parent.top + label a i := rfl

theorem local_index (m : ℕ) (i : a.labels) (x : Fin a.parent.width) :
    (rowNumbering a.labels m a.parent.width (.inr ⟨i,x⟩)).val =
      m + (x.val + a.parent.width * label a i) := rfl

theorem visible_label (g : a.parent.frame.G) (i : a.labels) :
    a.parent.problem.visible a.system g (Fin.natAdd a.parent.top (ordinal a i)) =
      Fin.natAdd a.parent.top (ordinal a ((a.parent.problem.onBlocks a.system).toPerm g i)) := by
  let f := blockNumbering a.parent.top a.labels
  let u := Equiv.Perm.sumCongr (a.parent.problem.output g)
    ((a.parent.problem.onBlocks a.system).toPerm g)
  change f.permCongr u (f (.inr i)) = _
  rw [Equiv.permCongr_apply,f.symm_apply_apply]
  rfl

variable (h : a.gate)

abbrev projected := (a.projectedTable h).packet a.projectedTop

theorem projected_cell (i k : a.labels) :
    (projected a h).body.2 (ordinal a i) (ordinal a k) =
      (a.parent.problem.projectCells a.system a.cells i k).map
        (GeneratorCoset.project a.projectedTop.action) := by
  let f := AttachmentOrder.number (I := a.labels)
  change (a.parent.problem.projectCells a.system a.cells (f.symm (f i)) (f.symm (f k))).map _ = _
  rw [f.symm_apply_apply,f.symm_apply_apply]

theorem projected_action (g : a.parent.frame.G) (i : a.labels) :
    (a.projectedTable h).action.act (ordinal a i) (a.parent.problem.visibleTop a.system g) =
      ordinal a ((a.parent.problem.onBlocks a.system).act i g) := by
  let f := AttachmentOrder.number (I := a.labels)
  change f ((a.parent.problem.newBlocks a.system).act (f.symm (f i))
    (a.parent.problem.visibleTop a.system g)) = _
  rw [f.symm_apply_apply,a.parent.problem.newBlocks_apply]

theorem projected_generator
    (c : Perm (a.parent.top + Fintype.card a.labels) × Perm (Fintype.card a.labels))
    (hc : c ∈ (projected a h).body.1) (i : a.labels) :
    c.1 (Fin.natAdd a.parent.top (ordinal a i)) = Fin.natAdd a.parent.top (c.2 (ordinal a i)) := by
  obtain ⟨z,_,rfl⟩ := List.mem_map.mp hc
  obtain ⟨g,rfl⟩ := (a.parent.problem.visible a.system).rangeRestrict_surjective z
  change a.parent.problem.visible a.system g (Fin.natAdd a.parent.top (ordinal a i)) =
    Fin.natAdd a.parent.top ((a.projectedTable h).action.act (ordinal a i)
      (a.parent.problem.visibleTop a.system g)⁻¹)
  rw [← map_inv,projected_action]
  exact visible_label a g i

abbrev roster := a.parent.problem.roster a.system a.base a.relations h.2 a.parent.pair

theorem roster_labels :
    ((roster a h).chart (a.parent.problem.baseView a.system a.base)).rows = labels a := rfl

theorem roster_owner (i : a.labels) (x : Fin a.parent.width) :
    ((roster a h).layout (a.parent.problem.baseView a.system a.base)).owner
      (rowNumbering a.labels (a.parent.top + Fintype.card a.labels) a.parent.width
        (.inr ⟨i,x⟩)) = some i :=
  GI.Abelian.Types.Ownership.owner_right _ _ _

end GI.Quartic.Large.Linear.Jobs.Join
