module

public import GIReduce.Bound.Height.Normalize.Pair

@[expose] public section

/-!
# The common independent hull in the two original covers

Every full row retained from the homogeneous common group can
be read in both original hulls. All maps use the same point
domain. Only the new top needs its subgroup inclusion.
-/

namespace GI.Faithful.Linked.Presented.Common

variable {G Q : Type} [Group G] [Group Q] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (C : x.Common)

def flatten : C.projection.hull →* Q × Perm n :=
  (C.Top.subtype.comp C.projection.read).prod C.projection.value

namespace Inside

variable {C} {A : x.Side} (h : C.Inside A)

include h in
theorem flatten_mem (v : C.projection.hull) : C.flatten v ∈ A.projection.hull := by
  intro i
  obtain ⟨g,hg,he⟩ := C.projection.replay v i
  obtain ⟨b,hb,hv⟩ := A.projection.replay (h.inclusion g) i
  exact ⟨b,hb.trans (congrArg Subtype.val hg),fun y hy => (hv y hy).trans (he y hy)⟩

def extend := C.flatten.codRestrict A.projection.hull h.flatten_mem

theorem extend_lift (g : C.group) :
    h.extend (C.projection.lift g) = h.inclusion g := rfl

end Inside

variable {A B : x.Side} (ha : C.Inside A) (hb : C.Inside B)

def joined := ha.extend.prod hb.extend

theorem joined_equal (v : C.projection.hull) :
    A.leftMap B (C.joined ha hb v) = A.rightMap B (C.joined ha hb v) := rfl

theorem joined_lift (g : C.group) :
    C.joined ha hb (C.projection.lift g) = A.joinMap B C ha hb g := rfl

theorem joined_iff (v : C.projection.hull) (p : A.Product B)
    (hp : A.leftMap B p = A.rightMap B p) :
    C.joined ha hb v = p ↔ C.flatten v = p.2.val := by
  constructor
  · exact fun h => congrArg (fun z : A.Product B => z.2.val) h
  intro h
  have he : p.2.val = p.1.val := congrArg (fun y : x.P.hull => y.val) hp.symm
  exact Prod.ext (Subtype.ext (h.trans he)) (Subtype.ext h)

end GI.Faithful.Linked.Presented.Common
