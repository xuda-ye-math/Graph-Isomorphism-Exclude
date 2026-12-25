module

public import GIReduce.LogSquared.Tables.FiberImage
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# A nonsingleton tagged fiber sees the whole simple factor

We compare the two kernels on the pure preimage. An element trivial
on the original rows fixes each incidence. Thus the new image is a
quotient of the original factor, and transitivity makes it nontrivial.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {j : ℕ} (a : (F.tags ρ j).Index)

def original (i : Fin k) := ρ.toPerm.comp (listGroup (F.gens i)).subtype

structure Genuine : Prop where
  simple : ∀ i, IsSimpleGroup (F.original ρ i).range
  perfect : ∀ i, Group.IsPerfect (F.original ρ i).range
  outside : ∀ i, ¬ Simple.NaturalAlternating (F.original ρ i).range

theorem pure_kernel :
    (F.original ρ (slot (F.mark ρ a))).ker ≤ (F.project ρ a).ker := by
  intro g hg
  have hf : g.val ∈ ρ.toPerm.ker := hg
  have ht : g.val ∈ τ.toPerm.ker := F.fixed _ g.property
  have he := F.edge_kernel ρ j (τ.toPerm.ker ⊓ ρ.toPerm.ker) inf_le_left inf_le_right
  have hx := Row.child_fixed (μ := (F.edges ρ j).tableAction.toPerm)
    (F.middle ρ j).layer a le_rfl
  exact MonoidHom.mem_ker.mpr (Subtype.ext (MonoidHom.mem_ker.mp
    (hx (show Subgroup.inclusion (F.pure_inside ρ a) g ∈
      (F.edges ρ j).tableAction.toPerm.ker.comap (F.stabilizer ρ a).subtype from he ⟨ht,hf⟩))))

abbrev width := (F.children ρ a).points.length

theorem nontrivial_image (hn : 1 < F.width ρ a) : Nontrivial (F.designated ρ a).group := by
  let i : Fin (F.width ρ a) := ⟨0,by omega⟩
  let b : Fin (F.width ρ a) := ⟨1,hn⟩
  obtain ⟨g,hg⟩ := F.designated_transitive ρ a i b
  refine ⟨g,1,fun he => ?_⟩
  rw [he,RightAction.act_one] at hg
  exact Nat.zero_ne_one (congrArg Fin.val hg)

theorem equivalent (hs : F.Genuine ρ) (hn : 1 < F.width ρ a) :
    Nonempty ((F.original ρ (slot (F.mark ρ a))).range ≃* (F.designated ρ a).group) := by
  let u := F.original ρ (slot (F.mark ρ a))
  have : IsSimpleGroup u.range := hs.simple _
  have : Nontrivial (F.project ρ a).range := F.nontrivial_image ρ a hn
  obtain ⟨e,_⟩ := Simple.equiv_of_kernel_le u.rangeRestrict u.rangeRestrict_surjective
    (F.project ρ a).rangeRestrict (F.project ρ a).rangeRestrict_surjective
    (u.ker_rangeRestrict.le.trans ((F.pure_kernel ρ a).trans (F.project ρ a).ker_rangeRestrict.ge))
  exact ⟨e⟩

theorem kind (hs : F.Genuine ρ) (hn : 1 < F.width ρ a) :
    IsSimpleGroup (F.designated ρ a).group ∧ Group.IsPerfect (F.designated ρ a).group ∧
    ¬ Simple.NaturalAlternating (F.designated ρ a).group := by
  obtain ⟨e⟩ := F.equivalent ρ a hs hn
  have := hs.simple (slot (F.mark ρ a))
  have := hs.perfect (slot (F.mark ρ a))
  refine ⟨e.symm.isSimpleGroup,Group.IsPerfect.ofSurjective (show Function.Surjective e.toMonoidHom from e.surjective),?_⟩
  rintro ⟨m,hm,⟨w⟩⟩
  exact hs.outside _ ⟨m,hm,⟨e.trans w⟩⟩

end Parts
end Flags
end GI.LogSquared.Star
