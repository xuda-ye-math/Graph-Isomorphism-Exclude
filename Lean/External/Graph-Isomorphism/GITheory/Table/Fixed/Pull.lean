module

public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# Pulling chief steps back through a surjection

Every normal subgroup between the two preimages contains the kernel,
so it is the preimage of an intermediate normal subgroup of the image.
The induced factor isomorphism preserves abelianness and cardinality.
-/

namespace GI.Tables.Fixed.Pull

open GI.ChiefStep

variable {H P : Type*} [Group H] [Group P] {B U : Subgroup P}
    [B.Normal] (f : H →* P) (hf : Function.Surjective f)

include hf in
theorem chief [U.Normal] (h : ChiefStep B U) : ChiefStep (B.comap f) (U.comap f) := by
  refine ⟨(Subgroup.comap_lt_comap_of_surjective hf).mpr h.strict, ?_⟩
  intro K hK hlow hhigh
  have h₁ : B ≤ K.map f := by
    simpa only [Subgroup.map_comap_eq_self_of_surjective hf] using Subgroup.map_mono (f := f) hlow
  have h₂ : K.map f ≤ U := (Subgroup.map_le_iff_le_comap).mpr hhigh
  have he : (K.map f).comap f = K := by
    rw [Subgroup.comap_map_eq, sup_eq_left.mpr ((f.ker_le_comap B).trans hlow)]
  rcases h.gap _ (hK.map f hf) h₁ h₂ with hlo | hhi
  · exact Or.inl (he.symm.trans (congrArg (Subgroup.comap f) hlo))
  · exact Or.inr (he.symm.trans (congrArg (Subgroup.comap f) hhi))

def quotient (B : Subgroup P) [B.Normal] :=
  QuotientGroup.map (B.comap f) B f le_rfl

theorem injective : Function.Injective (quotient f B) := by
  intro x y h
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  have he : (QuotientGroup.mk (f a) : P ⧸ B) = QuotientGroup.mk (f b) := h
  rw [QuotientGroup.eq] at he ⊢
  rwa [Subgroup.mem_comap, map_mul, map_inv]

include hf in
theorem surjective : Function.Surjective (quotient f B) :=
  QuotientGroup.map_surjective_of_surjective _ _ _ (QuotientGroup.mk_surjective.comp hf) _

noncomputable def equiv (B : Subgroup P) [B.Normal] : (H ⧸ B.comap f) ≃* (P ⧸ B) :=
  MulEquiv.ofBijective (quotient f B) ⟨injective f, surjective f hf⟩

theorem image :
    (sectionGroup (B.comap f) (U.comap f)).map (equiv f hf B).toMonoidHom = sectionGroup B U := by
  have he : (equiv f hf B).toMonoidHom.comp (QuotientGroup.mk' (B.comap f)) =
      (QuotientGroup.mk' B).comp f := by ext; rfl
  rw [sectionGroup, Subgroup.map_map, he, ← Subgroup.map_map,
    Subgroup.map_comap_eq_self_of_surjective hf]

noncomputable def factor (B U : Subgroup P) [B.Normal] :
    sectionGroup (B.comap f) (U.comap f) ≃* sectionGroup B U :=
  ((equiv f hf B).subgroupMap _).trans (MulEquiv.subgroupCongr (image f hf))

theorem commutative (e : H ≃* P) (hc : IsMulCommutative P) : IsMulCommutative H := by
  apply isMulCommutative_iff.mpr
  intro x y
  exact e.injective ((map_mul e x y).trans
    (((isMulCommutative_iff.mp hc) _ _).trans (map_mul e y x).symm))

include hf

theorem abelian :
    IsMulCommutative (sectionGroup (B.comap f) (U.comap f)) ↔
      IsMulCommutative (sectionGroup B U) :=
  ⟨commutative (factor f hf _ _).symm, commutative (factor f hf _ _)⟩

theorem order : Nat.card (sectionGroup (B.comap f) (U.comap f)) = Nat.card (sectionGroup B U) :=
  Nat.card_congr (factor f hf _ _).toEquiv

end GI.Tables.Fixed.Pull
