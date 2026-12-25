module

public import GITheory.LogSquared.Positions.RankNarrow

@[expose] public section

/-!
# The center and the commuting algebra of a lifted minimal layer
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace RankLayer
open Module
open scoped GI.Linear
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    {J : Subgroup (V ≃ₗ[E] V)} {M : Subgroup (J ⧸ center J)}

def read (M : Subgroup (J ⧸ center J)) : lift M →* M :=
  ((proj J).comp (lift M).subtype).codRestrict M (fun a => a.property)

theorem onto (M : Subgroup (J ⧸ center J)) : Surjective (read M) := by
  intro x
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective (center J) x.val
  exact ⟨⟨g,show proj J g ∈ M from hg.symm ▸ x.property⟩,Subtype.ext hg⟩

theorem read_ker (a : lift M) : a ∈ (read M).ker ↔ a.val ∈ center J := by
  rw [MonoidHom.mem_ker,Subtype.ext_iff]
  exact QuotientGroup.eq_one_iff _

variable [M.Normal]

theorem large_lift (hn : MinimalNormal M) : ¬ lift M ≤ center J := by
  intro h
  apply hn.nontrivial
  refine eq_bot_iff.mpr fun x hx => ?_
  obtain ⟨g,hg⟩ := onto M ⟨x,hx⟩
  exact congrArg Subtype.val (hg.symm.trans (MonoidHom.mem_ker.mp
    ((read_ker g).mpr (h g.property))))

theorem fixed_proper (hn : MinimalNormal M) : fixed M ≠ ⊤ := by
  intro he
  apply large_lift hn
  intro a ha
  exact mem_center_iff.mpr fun b =>
    (mem_centralizer_iff.mp (show b ∈ fixed M by rw [he]; exact mem_top _) a ha).symm

variable [Finite V] [Group.IsPerfect J] (hj : Linear.Primitive J)
include hj

theorem center_lift : (read M).ker = center (lift M) := by
  have hab : IsMulCommutative (lift M ⊓ fixed M : Subgroup J) :=
    le_centralizer_iff_isMulCommutative.mp (by
      intro a ha
      exact mem_centralizer_iff.mpr fun b hb => mem_centralizer_iff.mp ha.2 b hb.1)
  have h := Test.abelian_central hj (lift M ⊓ fixed M)
  ext x
  rw [read_ker]
  constructor
  · exact fun hx => mem_center_iff.mpr fun a => Subtype.ext (mem_center_iff.mp hx a.val)
  intro hx
  exact h ⟨x.property,mem_centralizer_iff.mpr fun a ha =>
    congrArg Subtype.val (mem_center_iff.mp hx ⟨a,ha⟩)⟩

theorem fixed_reducible (hn : MinimalNormal M) :
    ¬ Linear.Irreducible (J.subtype.comp (fixed M).subtype) := by
  intro h
  have := Test.irreducible_centralizer (fixed M) h
  apply large_lift hn
  refine le_trans ?_ (Test.abelian_central hj (centralizer (fixed M : Set J)))
  intro g hg
  exact mem_centralizer_iff.mpr fun a ha => (mem_centralizer_iff.mp ha g hg).symm

end RankLayer

end GI.LogSquared.Positions
end

