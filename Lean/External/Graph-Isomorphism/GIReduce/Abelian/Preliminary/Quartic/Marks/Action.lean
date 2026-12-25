module

public import GIReduce.Abelian.Preliminary.Quartic.Marks.Display
public import GITheory.Abelian.Heavy.Radical
public import GITheory.Abelian.Heavy.Unique

@[expose] public section

/-!
# Marks for the conjugation of an accepted subgroup

The accepted subgroup is characteristic. Its central quotient is a
direct power, and perfection makes passage to that quotient faithful
on automorphisms. The only kernel contributed by an inner automorphism
of the ambient group is the centralizer of the accepted subgroup.
-/

namespace GI.Abelian.Heavy

open Subgroup Function GI.Simple

variable {K : Type} [Group K] [Finite K] {E : Subgroup K} [E.Normal]
    {I T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d a : ℕ}

namespace Marks

omit [E.Normal] [Group.IsPerfect T] in
theorem count [Finite I] (e : (E ⧸ center E) ≃* (I → T)) :
    Nat.card I ≤ Nat.clog 2 (Nat.card K) := by
  have h := Nat.card_le_card_of_surjective _ (QuotientGroup.mk'_surjective (center E))
  rw [Nat.card_congr e.toEquiv,Nat.card_fun] at h
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact (Nat.pow_le_pow_left (show 2 ≤ Nat.card T from Finite.one_lt_card) _).trans
    (h.trans ((Subgroup.card_le_card_group E).trans (Nat.le_pow_clog (by decide) _)))

omit [Finite K] [E.Normal] [Finite T] [Group.IsPerfect T] in
theorem embeds [Nonempty I] (e : (E ⧸ center E) ≃* (I → T)) (hg : GammaHat d K) :
    EmbedsSym d T := by
  obtain ⟨i⟩ := (inferInstance : Nonempty I)
  let q := (Pi.evalMonoidHom (fun _ : I => T) i).comp e.toMonoidHom
  have hq : Surjective q := fun t => ⟨e.symm (fun _ => t),by simp [q]⟩
  exact (GammaHat.of_surjective q hq (GammaHat.of_surjective _
    (QuotientGroup.mk'_surjective (center E)) (hg.subgroup E))).simple

omit [Finite K] [E.Normal] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] in
theorem lift [Group.IsPerfect E] (e : (E ⧸ center E) ≃* (I → T))
    {s : ℕ} (ρ : MulAut (I → T) →* Equiv.Perm (Fin s)) (hρ : Injective ρ) :
    ∃ π : MulAut E →* Equiv.Perm (Fin s), Injective π :=
  ⟨ρ.comp ((MulAut.congr e).toMonoidHom.comp (Linear.Aut.project E)),
    hρ.comp ((MulAut.congr e).injective.comp (CentralProjection.project_injective E))⟩

end Marks

namespace Accept

variable (h : Accept E)
include h

theorem display (ord : ExceptionalOrder.{0} d a) (hg : GammaHat d K) :
    ∃ s ≤ Nat.clog 2 (Nat.card K) * (Scales.mk d).P ^ (33 + a),
      ∃ π : MulAut E →* Equiv.Perm (Fin s), Injective π := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup K)
  have : Group.IsSolvable (QuotientGroup.mk' c.intersection).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  obtain ⟨T,g,fin,simple,perfect,I,fi,ne,⟨e⟩⟩ :=
    h.power (QuotientGroup.mk'_surjective c.intersection) (radical_free c)
  have := h.perfect
  obtain ⟨s,hs,ρ,hρ⟩ := Marks.display (I := I) ord (Marks.embeds e hg)
  exact ⟨s,hs.trans (Nat.mul_le_mul_right _ (Marks.count e)),Marks.lift e ρ hρ⟩

theorem marks (ord : ExceptionalOrder.{0} d a) (hg : GammaHat d K) :
    ∃ s ≤ (Nat.clog 2 (Nat.card K) + 1) * (Scales.mk d).P ^ (33 + a),
      ∃ ρ : MulAut K →* Equiv.Perm (Fin s), ∀ x : K,
        ρ (MulAut.conj x) = 1 ↔ x ∈ centralizer (E : Set K) := by
  have := h.characteristic
  obtain ⟨s,hs,π,hπ⟩ := h.display ord hg
  refine ⟨s,hs.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)),
    π.comp (MulAut.characteristic E),fun x => ?_⟩
  rw [MonoidHom.comp_apply,map_eq_one_iff π hπ]
  have he : (MulAut.conjNormal (H := E)).ker = centralizer (E : Set K) :=
    Simple.conjugation_kernel (MulEquiv.refl E)
  have hx : MulAut.characteristic E (MulAut.conj x) = MulAut.conjNormal x :=
    MulEquiv.ext fun _ => Subtype.ext rfl
  rw [← he, MonoidHom.mem_ker, hx]

end Accept
end GI.Abelian.Heavy
