module

public import GITheory.Position.Batches.Mixed.Inherit
public import GIReduce.Position.Batches.Mixed.Presentation

@[expose] public section

/-!
# The smaller faithful permutation presentation

Retain the parent point domain, with anchors only on surviving positions.
The full ambient generators come from fixing the discarded coordinates.
The actual generators come from the projected cut kernel. Consequently
the point degree is constant along a recursive path.
-/

namespace GI.Position.Batches.Mixed

open Tables WreathAction

variable {G X L P : Type} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] [Group L] {A : Layout G X ι} {η : L →* A.ambient} {t : ℕ}

namespace Layout

variable (A : Layout G X ι) (B : Finset X)

def included : (A.shrink B).ambient →* A.ambient :=
  (A.complement B).subtype.comp (A.retainedEquiv B).symm.toMonoidHom

theorem included_inj : Function.Injective (A.included B) :=
  (A.complement B).subtype_injective.comp (A.retainedEquiv B).symm.injective

def keptDomain (d : Domain A.action P) : Domain (A.shrink B).action P where
  action := d.action.comap (A.included B)
  injective := (d.restrict _ (A.included_inj B)).injective
  anchor x := d.anchor x.val
  exact i := by
    ext g
    change g ∈ idle (A.shrink B).action i ↔
      A.included B g ∈ d.action.stabilizer (d.anchor i.val)
    rw [← d.exact,idle_iff]
    change g.val.outer i = i ∧ g.val.base i = 1 ↔
      A.included B g ∈ idle A.action i.val
    rw [idle_iff]
    change _ ↔ (inflate g.val).outer i.val = i.val ∧ (inflate g.val).base i.val = 1
    rw [(inflate_in _ i).1,(inflate_in _ i).2,Subtype.val_inj]
  points := d.points
  complete := d.complete

variable (η : L →* A.ambient) (p : Roster ((subsets A.action).comap η)) (i : p.Index)

def childMap : A.retainedGroup η p i →* (A.shrink (p.atRow i)).ambient :=
  (A.retainedEquiv (p.atRow i)).toMonoidHom.comp (A.projection η p i)

theorem childMap_inj : Function.Injective (A.childMap η p i) :=
  (A.retainedEquiv _).injective.comp (A.retainedGroup η p i).subtype_injective

theorem childMap_apply (g : A.retainedGroup η p i) :
    (A.retainedEquiv (p.atRow i)).symm (A.childMap η p i g) = A.projection η p i g :=
  (A.retainedEquiv _).symm_apply_apply _

end Layout

namespace Presentation

variable (R : Presentation A η P t) (B : Finset X)

theorem listed_distinct : (R.listed B).Nodup :=
  List.Nodup.pmap (fun _ _ _ _ h => congrArg Subtype.val h) (R.distinct.filter _)

variable [Fintype P] [DecidableEq P]

def retainedGenerators : List (A.shrink B).ambient :=
  (internalGenerators _ _ (A.independent_group R.domain R.positions R.ambient
    R.complete R.ambient_top B)).map (A.retainedEquiv B).toMonoidHom

theorem retainedGenerators_top : listGroup (R.retainedGenerators B) = ⊤ := by
  rw [retainedGenerators,listGroup_map,internalGenerators_top,
    Subgroup.map_top_of_surjective _ (A.retainedEquiv B).surjective]

theorem retainedGenerators_length :
    (R.retainedGenerators B).length ≤ R.ambient.length +
      (R.positions.length + R.domain.points.length) * Fintype.card P := by
  rw [retainedGenerators,List.length_map,internalGenerators,List.length_pmap]
  exact A.supported_length _ _ _ _

variable [Finite L] (p : Roster ((subsets A.action).comap η)) (i : p.Index)

def reduce : Presentation (A.shrink (p.atRow i)) (A.childMap η p i) P t where
  domain := A.keptDomain (p.atRow i) R.domain
  positions := R.listed (A.kept (p.atRow i))
  complete := R.listed_complete _
  distinct := R.listed_distinct _
  ambient := R.retainedGenerators _
  ambient_top := R.retainedGenerators_top _
  actual := A.projectedGenerators η p i R.actual R.actual_top
  actual_top := A.projectedGenerators_top η p i R.actual R.actual_top
  injective := A.childMap_inj η p i
  sizes := A.kept_local _ R.sizes

end Presentation
end GI.Position.Batches.Mixed
