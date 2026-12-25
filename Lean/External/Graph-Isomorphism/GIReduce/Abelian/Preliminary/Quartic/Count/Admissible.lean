module

public import GITheory.Abelian.Preliminary.Quartic.Count.Power
public import GIReduce.Abelian.Preliminary.Quartic.Marks.Numbered

@[expose] public section

/-!
# Marks within the faithful representation budget

The number of simple coordinates in an accepted subgroup costs at most
half the binary length of a faithful module. Apply this bound before
charging the permutation representation on each coordinate.
-/

namespace GI.Abelian.Heavy.Accept

open Subgroup Function GI.Simple

variable {K : Type} [Group K] [Finite K] {E : Subgroup K} [E.Normal]
    {d a v : ℕ} (h : Accept E)
include h

theorem display_of_cost {b : ℕ} (hg : GammaHat d K) (had : Preliminary.Admissible K v)
    (price : ∀ {I T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
      [Finite I], EmbedsSym d T → ∃ s ≤ Nat.card I * b,
        ∃ ρ : MulAut (I → T) →* Equiv.Perm (Fin s), Injective ρ) :
    ∃ s, 2 * s ≤ v * b ∧ ∃ π : MulAut E →* Equiv.Perm (Fin s), Injective π := by
  obtain ⟨c⟩ := ChiefSeries.exists_for (⊤ : Subgroup K)
  have : Group.IsSolvable (QuotientGroup.mk' c.intersection).ker := by
    rw [QuotientGroup.ker_mk']
    infer_instance
  obtain ⟨T,g,fin,simple,perfect,I,fi,ne,⟨e⟩⟩ :=
    h.power (QuotientGroup.mk'_surjective c.intersection) (radical_free c)
  have := h.perfect
  obtain ⟨s,hs,ρ,hρ⟩ := price (I := I) (Marks.embeds e hg)
  refine ⟨s,(Nat.mul_le_mul_left 2 hs).trans ?_,Marks.lift e ρ hρ⟩
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right b (had.quotient_power e)

theorem display_admissible (ord : ExceptionalOrder.{0} d a) (hg : GammaHat d K)
    (had : Preliminary.Admissible K v) :
    ∃ s, 2 * s ≤ v * (Scales.mk d).P ^ (33 + a) ∧
      ∃ π : MulAut E →* Equiv.Perm (Fin s), Injective π := by
  apply h.display_of_cost hg had
  intro I T g f s p i he
  exact Marks.display ord he

theorem marks_admissible (ord : ExceptionalOrder.{0} d a) (hg : GammaHat d K)
    (had : Preliminary.Admissible K v) :
    ∃ s, 2 * s ≤ v * (Scales.mk d).P ^ (33 + a) ∧
      ∃ ρ : MulAut K →* Equiv.Perm (Fin s), ∀ x : K,
        ρ (MulAut.conj x) = 1 ↔ x ∈ centralizer (E : Set K) := by
  have := h.characteristic
  obtain ⟨s,hs,π,hπ⟩ := h.display_admissible ord hg had
  refine ⟨s,hs,π.comp (MulAut.characteristic E),fun x => ?_⟩
  rw [MonoidHom.comp_apply,map_eq_one_iff π hπ]
  have he : (MulAut.conjNormal (H := E)).ker = centralizer (E : Set K) :=
    Simple.conjugation_kernel (MulEquiv.refl E)
  have hx : MulAut.characteristic E (MulAut.conj x) = MulAut.conjNormal x :=
    MulEquiv.ext fun _ => Subtype.ext rfl
  rw [← he,MonoidHom.mem_ker,hx]

theorem numbered_admissible (hg : GammaHat d K) (had : Preliminary.Admissible K v) :
    ∃ s, 2 * s ≤ v * GI.Quartic.requestScale d ∧
      ∃ ρ : MulAut K →* Equiv.Perm (Fin s), ∀ g f : MulAut K,
        ρ g = ρ f ↔ ∀ x ∈ E, g x = f x := by
  have := h.characteristic
  obtain ⟨s,hs,π,hπ⟩ := h.display_of_cost (b := d.factorial) hg had
    (fun {_ _} _ _ _ _ _ he => Marks.numbered he)
  refine ⟨s,hs.trans (Nat.mul_le_mul_left _ (GI.Quartic.factorial_le_request d)),
    π.comp (MulAut.characteristic E),fun g f => ?_⟩
  rw [MonoidHom.comp_apply,MonoidHom.comp_apply,hπ.eq_iff]
  exact ⟨fun he x hx => congrArg Subtype.val (DFunLike.congr_fun he (⟨x,hx⟩ : E)),
    fun he => MulEquiv.ext fun x => Subtype.ext (he x x.property)⟩

end GI.Abelian.Heavy.Accept
