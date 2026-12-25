module

public import GITheory.Group.Height.Outer.Geck.Torus.Basic

@[expose] public section

/-!
# Torus coordinates inside a subgroup

All ambient witnesses to the square and separation conditions lie
in the torus. Transport along the natural subgroup equivalences
preserves the tests for zero and for individual root lines.
-/

namespace GI.Geck.Bruhat.RootWeights

open Subgroup

variable {G ι : Type*} [Group G] {H U : Subgroup G} {X : ι → Subgroup G}
  {F : ι → Type*} [∀ i, Field (F i)] (w : RootWeights H X F)
  (K : Subgroup G) (hh : H ≤ K) (hx : ∀ i, X i ≤ K)

def inSubgroup : RootWeights (H.subgroupOf K) (fun i => (X i).subgroupOf K) F where
  x i a := ⟨w.x i a,hx i (w.x_mem i a)⟩
  add i a b := Subtype.ext (w.add i a b)
  inj i _ _ he := w.inj i (congrArg Subtype.val he)
  mem i g := by
    constructor
    · intro hg
      obtain ⟨a,ha⟩ := (w.mem i g.val).mp hg
      exact ⟨a,Subtype.ext ha⟩
    rintro ⟨a,rfl⟩
    exact w.x_mem i a
  χ i := (w.χ i).comp (subgroupOfEquivOfLe hh).toMonoidHom
  scale i h a := Subtype.ext (w.scale i (subgroupOfEquivOfLe hh h) a)

theorem squares_subgroup (hs : w.Squares) : (w.inSubgroup K hh hx).Squares := by
  intro i a
  obtain ⟨h,he⟩ := hs i a
  exact ⟨(subgroupOfEquivOfLe hh).symm h,he⟩

theorem separated_subgroup (hs : w.Separated) : (w.inSubgroup K hh hx).Separated := by
  intro i j hij
  obtain ⟨h,hi,hj⟩ := hs i j hij
  exact ⟨(subgroupOfEquivOfLe hh).symm h,hi,hj⟩

variable {w}

def Coordinates.inSubgroup (c : w.Coordinates U) (hu : U ≤ K) :
    (w.inSubgroup K hh hx).Coordinates (U.subgroupOf K) where
  get u := c.get (subgroupOfEquivOfLe hu u)
  zero u hz := (subgroupOfEquivOfLe hu).injective ((c.zero (subgroupOfEquivOfLe hu u) hz).trans
    (map_one (subgroupOfEquivOfLe hu)).symm)
  le i := subgroupOf_mono K (c.le i)
  line i u := c.line i (subgroupOfEquivOfLe hu u)
  scale h u v he := c.scale (subgroupOfEquivOfLe hh h) (subgroupOfEquivOfLe hu u)
    (subgroupOfEquivOfLe hu v) (congrArg Subtype.val he)

end GI.Geck.Bruhat.RootWeights
