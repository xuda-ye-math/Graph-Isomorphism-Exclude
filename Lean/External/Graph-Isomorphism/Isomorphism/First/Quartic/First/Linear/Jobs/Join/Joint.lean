module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Numbered
public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Columns
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Columns
public import Isomorphism.First.Alternative.Short.Number.Sum
public import GIMachine.First.Seed.Projection

@[expose] public section

/-!
# Computing the joint generator permutations

The stored block images describe a right action. The permutation codec
instead stores the inverse action, so we first tabulate the stored images
and invert the resulting permutation. Concatenating this numbered copy
with the old top and compressing the list recovers the exact generating
list used in the projected query.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Vector.Homogeneous.Relative
open Jobs.Transport (Cursor)

namespace Query

variable (q : Query)

abbrev count := Fintype.card q.a.labels
abbrev orderIndex := AttachmentOrder.number (I := q.a.labels)
abbrev dimension := q.child.top + q.count
abbrev joint := q.child.problem.visible q.a.system
abbrev blockPerm (g : q.child.frame.G) :=
  q.orderIndex.permCongr ((q.child.problem.onBlocks q.a.system).toPerm g)
abbrev jointList := q.child.frame.gens.map q.joint
abbrev numbered := q.a.projectedTop.gens.map q.a.projectedTop.action

theorem inverse_action (g : q.child.frame.G) (i : Fin q.count) :
    ((q.blockPerm g)⁻¹ i).val = q.action g (q.orderIndex.symm i) := by
  let σ := q.child.problem.onBlocks q.a.system
  change (q.orderIndex ((σ.toPerm g)⁻¹ (q.orderIndex.symm i))).val = _
  rw [RightAction.inv_toPerm_apply]
  rfl

theorem joint_eq (g : q.child.frame.G) :
    Lift.block q.child.top q.count (q.child.problem.output g,q.blockPerm g) = q.joint g := by
  apply Equiv.ext
  intro y
  obtain ⟨z,rfl⟩ := (finSumFinEquiv (m := q.child.top) (n := q.count)).surjective y
  cases z with
  | inl i =>
    rw [finSumFinEquiv_apply_left,Lift.left]
    let f := blockNumbering q.child.top q.a.labels
    let u := Equiv.Perm.sumCongr (q.child.problem.output g)
      ((q.child.problem.onBlocks q.a.system).toPerm g)
    change _ = f.permCongr u (f (.inl i))
    rw [Equiv.permCongr_apply,f.symm_apply_apply]
    rfl
  | inr i =>
    obtain ⟨s,rfl⟩ := q.orderIndex.surjective i
    rw [finSumFinEquiv_apply_right,Lift.right]
    change Fin.natAdd q.child.top (q.blockPerm g (q.orderIndex s)) = _
    rw [blockPerm,Equiv.permCongr_apply,q.orderIndex.symm_apply_apply]
    exact (visible_label q.a g s).symm

theorem compressed : q.numbered = compressGenerators q.jointList := by
  let D := q.child.problem.projectRaw q.a.system
  change (Tables.Fibers.compress D D.gens).map D.action = _
  rw [Tables.Fibers.compress_map]
  change compressGenerators ((q.child.frame.gens.map
    (q.child.problem.visibleTop q.a.system)).map D.action) = _
  rw [List.map_map]
  rfl

end Query

namespace Data

variable {α : Type} {Γ : Context α} {X : α → Query}
    (h : Data Γ X) (u : ∀ a, Fin (X a).child.frame.gens.length)
    (hu : Num Γ (fun a => (u a).val))

include h

theorem liftFin (n : α → ℕ) : Data (Γ.bindFin n) (fun z => X z.1) :=
  of_word (h.word.liftFin n)

theorem jointDegree : Num Γ (fun a => (X a).dimension) :=
  h.parent.topDegree.add h.count

include hu in
theorem blocks : Scan.Table Γ (fun a =>
    (X a).blockPerm ((X a).child.frame.gens.get (u a))) := by
  let n := fun a => (X a).count
  let β := Σ a, Fin (n a)
  let ix := fun z : β => (X z.1).orderIndex.symm z.2
  have hi : Num (Γ.bindFin n) (fun z => label (X z.1).a (ix z)) := by
    apply (Num.finIndex Γ n).congr
    intro z
    exact congrArg Fin.val ((X z.1).orderIndex.apply_symm_apply z.2).symm
  have values := (h.liftFin n).image ix hi (fun z => u z.1) (hu.liftFin n)
  have inv : Scan.Table Γ (fun a =>
      ((X a).blockPerm ((X a).child.frame.gens.get (u a)))⁻¹) :=
    Scan.table h.count (values.congr fun z => ((X z.1).inverse_action _ z.2).symm)
  simpa only [inv_inv] using inv.inv h.count

include hu in
theorem joint : Scan.Table Γ (fun a =>
    (X a).joint ((X a).child.frame.gens.get (u a))) := by
  have top : Scan.Table Γ (fun a => (X a).child.problem.output
      ((X a).child.frame.gens.get (u a))) :=
    Cursor.lookup (c := fun a => Codec.permutation (X a).child.top)
      (fun a => (X a).child.frame.gens) (fun a => (X a).child.problem.output)
      (fun a => Cursor.perm (X a).child.top) h.parent.columns.tops (i := u) hu
  have out := ShortRead.block_table h.parent.topDegree h.count top (h.blocks u hu)
  simpa only [Query.joint_eq] using out

theorem jointList : PermList Γ (fun a => (X a).jointList) :=
  let n := fun a => (X a).child.frame.gens.length
  Cursor.pack (c := fun a => Codec.permutation (X a).dimension)
    (fun a => (X a).child.frame.gens) (fun a => (X a).joint) h.parent.count
    ((h.liftFin n).joint Sigma.snd (Num.finIndex Γ n))

theorem numbered : PermList Γ (fun a => (X a).numbered) := by
  apply Word.congr (h.jointList.compressed h.jointDegree)
  intro a
  exact congrArg (Codec.permutation (X a).dimension).list.put (X a).compressed.symm

end Data
end GI.Quartic.Large.Linear.Jobs.Join
