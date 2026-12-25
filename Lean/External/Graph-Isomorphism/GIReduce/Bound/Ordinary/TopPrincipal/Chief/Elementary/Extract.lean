module

public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Prime
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Elementary.Powers

@[expose] public section

/-!
# Extracting an elementary section by short generators

Find a quotient atom below the given upper subgroup. Its image has
prime order, recovered by a bounded scan in the permutation cover.
Grow the lower subgroup by all conjugates of the lift, retaining
the normal closure routine's short generator bound.
-/

namespace GI.Vector.Affine.Frame.Chief

open GI.ChiefStep Subgroup

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]

def elementary (N : Frame.{0,0} p P d) (B U : N.NormalNode)
    (h : B.group < U.group) (ha : IsMulCommutative (sectionGroup B.group U.group)) :
    {z : Elementary N B // z.upper.group ≤ U.group} := by
  let a := B.belowAtom N.domain U h
  let π := QuotientGroup.mk' B.group
  have : (sectionGroup B.group U.group).Normal := section_normal
  have hm : π a.val.val ∈ sectionGroup B.group U.group :=
    mem_map_of_mem π a.val.property
  let q := atomPrime N B a.val.val (prime_of_atom a.property hm)
  let W := B.grow N.domain N.gens N.generated a.val.val
  have hl : W.group ≤ U.group := B.grow_le N.domain N.gens N.generated _ h.le a.val.property
  have hs := B.strict N.domain N.gens N.generated a.val.val a.property
  have hc : IsMulCommutative (sectionGroup B.group W.group) :=
    isMulCommutative_anti (map_mono (f := π) hl)
  refine ⟨⟨W,hs,q.val,q.property.1,q.property.2.1,hc,?_⟩,hl⟩
  have hp := powers_of_lift π hm q.property.2.2
  rw [show π.ker = B.group from QuotientGroup.ker_mk' _] at hp
  exact hp

end GI.Vector.Affine.Frame.Chief
