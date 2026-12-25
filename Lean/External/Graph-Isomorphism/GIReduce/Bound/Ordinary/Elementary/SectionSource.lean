module

public import GIReduce.Bound.Ordinary.Elementary.Origin
public import GIReduce.Bound.Ordinary.Elementary.Support

@[expose] public section

/-!
# Recovering the conjugation source from an affine leaf

Take the inverse image of the invariant subspace in the original
group. It already maps additively onto the leaf through the stored
linear projection. The first coordinate of each lifted pair gives
both conjugators needed by the source relation.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Elementary.Task

open GI.Faithful.Layer GI.Vector.Source
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k : ℕ} {j : Internal d} {hd : 5 ≤ d}
    {B U : Slice (j.single hd).J} [v : B.VectorLayer U] (q : Task B U k)

def agents : Subgroup j.cover.group where
  carrier := {g | ∃ x : q.leaf.source.part, B.cover.project g = x.val.toMul.val}
  one_mem' := ⟨0,map_one _⟩
  mul_mem' := by
    rintro g h ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,by erw [map_mul,hx,hy]; rfl⟩
  inv_mem' := by
    rintro g ⟨x,hx⟩
    exact ⟨-x,by erw [map_inv,hx]; rfl⟩

def inside (g : q.agents) : q.leaf.source.part :=
  Classical.choose (show ∃ x : q.leaf.source.part, B.cover.project g.val = x.val.toMul.val
    from g.property)

theorem inside_eq (g : q.agents) :
    B.cover.project g.val = (q.inside g).val.toMul.val :=
  Classical.choose_spec (show ∃ x : q.leaf.source.part, B.cover.project g.val = x.val.toMul.val
    from g.property)

theorem inside_of (g : q.agents) (x : q.leaf.source.part)
    (hx : B.cover.project g.val = x.val.toMul.val) : q.inside g = x :=
  Subtype.ext (Additive.toMul.injective (Subtype.ext ((q.inside_eq g).symm.trans hx)))

theorem inside_mul (g h : q.agents) : q.inside (g*h) = q.inside g + q.inside h := by
  apply q.inside_of
  erw [Subgroup.coe_mul,map_mul,q.inside_eq g,q.inside_eq h]
  rfl

theorem inside_onto : Function.Surjective q.inside := by
  intro x
  obtain ⟨g,hg⟩ := B.cover.project_surjective x.val.toMul.val
  exact ⟨⟨g,x,hg⟩,q.inside_of _ _ hg⟩

def value (g : q.agents) := q.leaf.source.project (q.inside g)

theorem realizes (g : q.leaf.frame.G) :
    Realizes j.cover.group q.leaf.frame.action q.agents q.value (q.first g) g := by
  intro x
  obtain ⟨y,hy,he⟩ := q.leaf.source.carry g (q.inside x)
  have ht : B.cover.project ((q.first g)⁻¹*x.val*q.first g) = y.val.toMul.val := by
    erw [map_mul,map_mul,map_inv,q.inside_eq x,← hy]
    exact (Slots.act (v := v) B U (q.first g) (q.inside x).val).symm
  let z : q.agents := ⟨_,y,ht⟩
  exact ⟨z,rfl,(congrArg q.leaf.source.project (q.inside_of z y ht)).trans he.symm⟩

def origin : Origin j.cover.group q.leaf.frame.action where
  A := q.agents
  project := q.value
  mul g h := by rw [value,q.inside_mul,map_add]; rfl
  onto := q.leaf.source.onto.comp q.inside_onto
  lift g := ⟨q.first g,q.realizes g,by rw [← map_inv]; exact q.realizes _⟩

end GI.Faithful.Ordinary.Elementary.Task
