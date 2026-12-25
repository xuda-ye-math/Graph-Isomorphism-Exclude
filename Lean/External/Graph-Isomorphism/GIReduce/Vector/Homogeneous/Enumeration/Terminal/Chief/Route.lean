module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Token
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Display
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Solution

@[expose] public section

/-!
# Decoding independent words for a mixed row

Use the outer permutation on small slots and project the letter
permutation to each retained atom. A stationary word per active
position, with the prescribed partial reading, then suffices.
-/

noncomputable section

namespace GI.Vector.Coordinates.Table

open Equiv GI.Position.Batches.Mixed

variable {G S τ β : Type} [Group G] [Fintype S] [DecidableEq S] [DecidableEq τ]
    [Fintype β] [DecidableEq β] {B : β → Type} [∀ b, Fintype (B b)]
    [∀ b, DecidableEq (B b)] (L : Table G S τ B)

abbrev AmbientAt := L.layout.ambient

def sources : L.layout.ambient →* Perm S :=
  L.slotEquiv.permCongrHom.toMonoidHom.comp L.layout.smallPermutation

theorem sources_outer (w : L.layout.ambient) (x : S) :
    w.val.outer (.inl x) = .inl (L.sources w x) :=
  congrArg Subtype.val (L.slotEquiv.symm_apply_apply
    (L.layout.smallPermutation w (L.slotEquiv.symm x))).symm

theorem sources_kind (w : L.layout.ambient) (x : S) :
    L.kind (L.sources w x) = L.kind x := by
  have h := L.layout.color_eq w (.inl x)
  rw [L.sources_outer] at h
  exact Sum.inl.inj h

def decodeShift : L.Shift L.layout.ambient where
  π := L.sources
  preserves := L.sources_kind
  step w x := w.val.base (.inl (L.sources w x))
  mem w x := by
    have h : w.val.base (.inl (L.sources w x)) ∈ L.groups (L.kind (L.sources w x)) :=
      L.layout.local_mem w (.inl (L.sources w x))
    rwa [L.sources_kind] at h
  mul g h x := by
    rw [map_mul,Perm.mul_apply,← L.sources_outer,Subgroup.coe_mul,Wreath.mul_base,
      Perm.inv_def,Equiv.symm_apply_apply]

theorem projection_outer (w : L.layout.ambient) (b : β) (x : B b) :
    w.val.outer (.inr ⟨b,x⟩) = .inr ⟨b,(L.projection b w).val x⟩ :=
  congrArg Subtype.val ((L.atomEquiv b).apply_symm_apply
    ((L.restrict b w).val (L.atomEquiv b x))).symm

theorem decodedShift (w : L.layout.ambient) : L.decodeShift.actual L.projection w = w := by
  apply Subtype.ext
  refine Wreath.ext (funext ?_) (Perm.ext ?_)
  · rintro (x | ⟨b,y⟩)
    · change w.val.base (.inl (L.sources w ((L.sources w)⁻¹ x))) = _
      rw [Perm.inv_def,Equiv.apply_symm_apply]
    · exact (Subgroup.mem_bot.mp (show w.val.base (.inr ⟨b,y⟩) ∈ (⊥ : Subgroup G) from
        L.layout.local_mem w (.inr ⟨b,y⟩))).symm
  rintro (x | ⟨b,y⟩)
  · exact (L.sources_outer w x).symm
  · exact (L.projection_outer w b y).symm

end GI.Vector.Coordinates.Table

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

namespace AtomRow

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount
variable (z : C.AtomRow)

abbrev representative (i : z.Small) := z.orbit.embed (z.orbit.kind i)
abbrev localTypes (j : z.orbit.Rep) := (z.smallGroup (z.orbit.embed j)).L
abbrev groups := LocalProduct.groups z.localTypes
abbrev table := z.orbit.table z.labels z.groups

variable (w : z.table.AmbientAt)

abbrev source := z.table.sources w

theorem outer_source (i : z.Small) : w.val.outer (.inl i) = .inl (z.source w i) :=
  z.table.sources_outer w i

abbrev bigValue (j : z.Big) :=
  ((retainedEquiv (z.labels j) (z.J j) (z.hJ j)).symm (readProduct z.labels z.table w j)).val

set_option maxHeartbeats 700000 in
structure Routing where
  small : ∀ i : z.Small, C.slotFix (z.representative i).val
  small_ok : ∀ i, z.smallToken (z.representative i) (small i) =
    some (w.val.base (.inl (z.source w i)) (z.orbit.kind i))
  big : ∀ j : z.Big, C.slotFix j.val
  big_ok : ∀ j, z.token j.val (z.compressed j) (big j) = some (z.bigValue w j)

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
