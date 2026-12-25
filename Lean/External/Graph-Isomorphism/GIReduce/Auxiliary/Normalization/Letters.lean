module

public import GIReduce.Auxiliary.Normalization.Path
public import GITheory.Group.Blocks.Kernel

@[expose] public section

/-!
# Reading cells using the order of the input alphabet

Sifting the permutations of one cell computes the order of that image.
Sifting the original permutations with the cell first computes its
kernel. The cell action itself need not be faithful.
-/

namespace GI.Auxiliary.Normalization

open Equiv GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq G] [Fintype X] [DecidableEq X]
  {π : G →* Perm X} {s : ℕ} {f : Frame π s}

namespace Cell

variable (d : Domain X) (c : Cell X)

def letters : List c.points :=
  (d.inside c.points).attach.map fun y => ⟨y.val,(d.mem_inside c.points y.val).mp y.property⟩

omit [Fintype X] in
theorem lists (y : c.points) : y ∈ c.letters d := by
  have h := (d.mem_inside c.points y.val).mpr y.property
  exact List.mem_map.mpr ⟨⟨y.val,h⟩,List.mem_attach _ _,rfl⟩

omit [Fintype X] in
theorem listed_size : (c.letters d).length = c.size := by
  rw [letters,List.length_map,List.length_attach,d.inside_length]
  rfl

end Cell

namespace Path

variable (x : Path π s) (D : Data π) (u : Focus x.frame)

def imageSize :=
  let ρ := RightAction.ofPerm (MonoidHom.id (Perm u.cell.points))
  let l := u.cell.letters D.letters
  Sift.order (Sift.tentative ρ l (Sift.strongList ρ l (x.localList.map u.action)))

omit [DecidableEq G] [Fintype X] in
theorem imageSize_eq : x.imageSize D u = Nat.card u.action.range := by
  let ρ := RightAction.ofPerm (MonoidHom.id (Perm u.cell.points))
  have hi : Function.Injective ρ.toPerm := by
    rw [show ρ = _ from rfl,RightAction.toPerm_ofPerm]
    exact Function.injective_id
  have h := (Sift.strongList_correct ρ (Sift.isBase_of_faithful _
    hi (u.cell.letters D.letters) (u.cell.lists D.letters) (listGroup (x.localList.map u.action)))).2.2.order_eq
  rw [listGroup_map,x.local_top,← MonoidHom.range_eq_map] at h
  exact h

def reading := RightAction.ofPerm (π.comp x.frame.K.subtype)

include D in
omit [DecidableEq G] [Fintype X] in
theorem reads : Function.Injective x.reading.toPerm := by
  rw [reading,RightAction.toPerm_ofPerm]
  exact D.inj.comp x.frame.K.subtype_injective

def kernel := x.reading.kernelList (RightAction.ofPerm u.action) D.letters.points
  (u.cell.letters D.letters) x.localList

omit [DecidableEq G] in
theorem kernel_eq : listGroup (x.kernel D u) = u.action.ker := by
  unfold kernel
  rw [RightAction.kernelList_correct _ _ _ _ _ (u.cell.lists _)
    (RightAction.sum_base_of_faithful _ _ _ _ D.letters.full (x.reads D) _),
    x.local_top,top_inf_eq,RightAction.toPerm_ofPerm]

end Path

end GI.Auxiliary.Normalization
