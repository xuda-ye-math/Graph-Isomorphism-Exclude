module

public import GITheory.Group.Simple.Alternating.Support.Majority

@[expose] public section

/-!
# The active letters commute with arbitrary relabeling
-/

namespace GI.Simple.Support

open Equiv

variable {X : Type*} [Fintype X] [DecidableEq X] (U V : Subgroup (alternatingGroup X))
    (f : Perm X) (he : U.map (MulAut.conjNormal f).toMonoidHom = V)

include he

theorem triple_relabel (x y z : X) : triple U x y z ↔ triple V (f x) (f y) (f z) := by
  have hmap : (U.map (alternatingGroup X).subtype).map (MulAut.conj f).toMonoidHom =
      V.map (alternatingGroup X).subtype := by
    rw [← he,Subgroup.map_map,Subgroup.map_map]
    rfl
  have hm : (MulAut.conj f).toMonoidHom (swap x y * swap x z) =
      swap (f x) (f y) * swap (f x) (f z) := by
    change f * (swap x y * swap x z) * f⁻¹ = _
    rw [← mul_assoc,mul_swap_eq_swap_mul f x y,mul_assoc (swap _ _) f,mul_swap_eq_swap_mul f x z,
      ← mul_assoc, mul_assoc _ f,mul_inv_cancel,mul_one]
  rw [triple,triple,← hm,← hmap,Subgroup.mem_map_iff_mem (MulAut.conj f).injective]
  simp

variable [DecidablePred (· ∈ U)] [DecidablePred (· ∈ V)]

theorem anchors_relabel (x y : X) :
    (anchors U x y).map f.toEmbedding = anchors V (f x) (f y) := by
  ext z
  obtain ⟨z,rfl⟩ := f.surjective z
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_anchors,mem_anchors]
  exact triple_relabel U V f he _ _ _

theorem partners_relabel (x : X) :
    (partners U x).map f.toEmbedding = partners V (f x) := by
  ext y
  obtain ⟨y,rfl⟩ := f.surjective y
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,mem_partners,mem_partners,
    paired,paired,← anchors_relabel U V f he,Finset.card_map]

theorem equivariant : (active U).map f.toEmbedding = active V := by
  ext x
  obtain ⟨x,rfl⟩ := f.surjective x
  rw [Finset.mem_map_equiv,Equiv.symm_apply_apply,← not_iff_not,inactive,inactive,
    ← partners_relabel U V f he,Finset.card_map]

end GI.Simple.Support
