module

public import GIReduce.Table.Fixed.Lift

@[expose] public section

/-!
# A group-only problem on a faithful permutation image

The image generators are compressed on b points. Its series starts at
the trivial subgroup. After lifting the series, the lower endpoint is
the kernel of the original row action, including all invisible elements.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Bound

structure ImageTask (d k : ℕ) where
  N : ℕ
  min_size : 16 ≤ N
  b : ℕ
  rows : b ≤ N
  P : Subgroup (Equiv.Perm (Fin b))
  gens : List P
  generated : listGroup gens = ⊤
  length : gens.length ≤ b ^ 2
  classBound : GammaHat d P
  primitive : (RightAction.ofPerm P.subtype).Primitive
  large : d < b
  order : (imageCap k).eval (Scales.mk d).P N < Nat.card P

variable {H : Type} [Group H] {d k s : ℕ}

def ImageTask.base (x : ImageTask d k) : Numbered d x.b x.P :=
  ⟨x.P.subtype, x.P.subtype_injective, x.gens, x.generated, x.classBound⟩

namespace Task

variable (x : Task d k s H)

def projection : Projection d s x.b H x.action.toPerm.range where
  base := x.base
  degree := x.length
  target := x.action.toPerm.range.subtype
  faithful := x.action.toPerm.range.subtype_injective
  project := x.action.toPerm.rangeRestrict
  onto := x.action.toPerm.rangeRestrict_surjective

def raw : Numbered d x.b x.action.toPerm.range where
  action := x.projection.target
  injective := x.projection.faithful
  gens := x.base.gens.map x.projection.project
  generated := by
    rw [listGroup_map, x.base.generated, Subgroup.map_top_of_surjective _ x.projection.onto]
  classBound := Image.class_image _ x.base.classBound

def image : ImageTask d k where
  N := x.N
  min_size := x.min_size
  b := x.b
  rows := x.rows
  P := x.action.toPerm.range
  gens := Fibers.compress x.raw x.raw.gens
  generated := (Fibers.compress_exact _ _).trans x.raw.generated
  length := Fibers.compress_length _ _
  classBound := x.raw.classBound
  primitive := x.primitive.range
  large := x.large
  order := x.order

def restore (D : Chain x.image.P x.b ⊥) : Chain H s x.action.toPerm.ker :=
  x.action.toPerm.ker_rangeRestrict ▸ x.projection.liftChain D

private theorem sizes_cast {A B : Subgroup H} (e : A = B) (D : Chain H s A) :
    (e ▸ D : Chain H s B).sizes = D.sizes := by subst e; rfl

private theorem narrow_cast {A B : Subgroup H} {N : ℕ} (e : A = B) (D : Chain H s A)
    (h : D.narrow N) : (e ▸ D : Chain H s B).narrow N := by subst e; exact h

theorem restore_sizes (D : Chain x.image.P x.b ⊥) : (x.restore D).sizes = D.sizes :=
  (sizes_cast x.action.toPerm.ker_rangeRestrict (x.projection.liftChain D)).trans
    (x.projection.lift_sizes D)

theorem restore_narrow (D : Chain x.image.P x.b ⊥) (h : D.narrow x.N) :
    (x.restore D).narrow x.N :=
  narrow_cast x.action.toPerm.ker_rangeRestrict _ (x.projection.lift_narrow D h)

end Task

end GI.Tables.Fixed
