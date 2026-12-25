module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Action
public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Numbered marks at the quartic request scale

If the request width may use the quartic proof's full scale, number the
elements of each simple group. No estimate for exceptional automorphisms
or recognition of alternating letters is needed.
-/

namespace GI.Abelian.Heavy

open Subgroup Function GI.Simple

variable {K : Type} [Group K] [Finite K] {E : Subgroup K} [E.Normal] {d : ℕ}

namespace Marks

theorem numbered {I T : Type} [Group T] [Finite T] [IsSimpleGroup T]
    [Group.IsPerfect T] [Finite I] (h : EmbedsSym d T) :
    ∃ s ≤ Nat.card I * d.factorial,
      ∃ ρ : MulAut (I → T) →* Equiv.Perm (Fin s), Injective ρ := by
  obtain ⟨φ,hφ⟩ := h
  have hs := Nat.card_le_card_of_injective φ hφ
  rw [Nat.card_perm,Nat.card_fin] at hs
  let e := Finite.equivFin (I × T)
  have hi : Injective (MulAut.toPerm T) :=
    fun _ _ he => MulEquiv.ext fun g => DFunLike.congr_fun he g
  refine ⟨_,?_,e.permCongrHom.toMonoidHom.comp (action (MulAut.toPerm T)),?_⟩
  · rw [Nat.card_prod]
    exact Nat.mul_le_mul_left _ hs
  exact e.permCongrHom.injective.comp (faithful _ hi)

end Marks

namespace Accept

variable (h : Accept E)
include h

theorem numbered_display (hg : GammaHat d K) :
    ∃ s ≤ Nat.clog 2 (Nat.card K) * d.factorial,
      ∃ π : MulAut E →* Equiv.Perm (Fin s), Injective π := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup K)
  have : Group.IsSolvable (QuotientGroup.mk' c.intersection).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  obtain ⟨T,g,fin,simple,perfect,I,fi,ne,⟨e⟩⟩ :=
    h.power (QuotientGroup.mk'_surjective c.intersection) (radical_free c)
  have := h.perfect
  obtain ⟨s,hs,ρ,hρ⟩ := Marks.numbered (I := I) (Marks.embeds e hg)
  exact ⟨s,hs.trans (Nat.mul_le_mul_right _ (Marks.count e)),Marks.lift e ρ hρ⟩

/-- Equality of the permutations tests the whole restriction to the
accepted subgroup, even for two ambient automorphisms that are not inner. -/
theorem numbered_marks (hg : GammaHat d K) :
    ∃ s ≤ Nat.clog 2 (Nat.card K) * GI.Quartic.requestScale d,
      ∃ ρ : MulAut K →* Equiv.Perm (Fin s), ∀ g h : MulAut K,
        ρ g = ρ h ↔ ∀ x ∈ E, g x = h x := by
  have := h.characteristic
  obtain ⟨s,hs,π,hπ⟩ := h.numbered_display hg
  refine ⟨s,hs.trans (Nat.mul_le_mul_left _ (GI.Quartic.factorial_le_request d)),
    π.comp (MulAut.characteristic E), fun g f => ?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hπ.eq_iff]
  exact ⟨fun he x hx => congrArg Subtype.val (DFunLike.congr_fun he (⟨x,hx⟩ : E)),
    fun he => MulEquiv.ext fun x => Subtype.ext (he x x.property)⟩

end Accept
end GI.Abelian.Heavy
