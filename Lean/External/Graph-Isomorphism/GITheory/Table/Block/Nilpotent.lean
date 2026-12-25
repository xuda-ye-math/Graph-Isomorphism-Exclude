module

public import GITheory.Table.Block.Order
public import GITheory.Group.Simple.Orbits
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.Nat.Prime.Factorial

@[expose] public section

/-!
# Nilpotent primitive images are short

A normal prime-order subgroup of a faithful primitive image must act
transitively, so its order bounds the degree. Membership in GammaHat d
forces that prime to divide d factorial. A nontrivial nilpotent image
always has such a normal subgroup. The action kernel is unrestricted.
-/

namespace GI.Tables.Image

variable {G : Type} [Group G] {d n : ℕ} (ρ : RightAction G (Fin n))

theorem prime_card_le (hc : GammaHat d G) (hp : (Nat.card G).Prime) : Nat.card G ≤ d := by
  have hs := isSimpleGroup_of_prime_card (α := G) (hp := ⟨hp⟩) rfl
  obtain ⟨f, hf⟩ := hc.simple
  have h := Subgroup.card_dvd_of_injective f hf
  rwa [Nat.card_perm, Nat.card_fin, hp.dvd_factorial] at h

theorem normal_card (h : ρ.Primitive) (M : Subgroup ρ.toPerm.range)
    [M.Normal] (hn : M ≠ ⊥) : n ≤ Nat.card M := by
  let σ := RightAction.ofPerm ρ.toPerm.range.subtype
  have hf : Function.Injective σ.toPerm := by
    rw [show σ = _ from rfl, RightAction.toPerm_ofPerm]
    exact ρ.toPerm.range.subtype_injective
  have he := h.range.normal_transitive hf M hn
  have hi := h.nontrivial
  obtain ⟨i⟩ := (inferInstance : Nonempty (Fin n))
  simpa only [Nat.card_fin] using Nat.card_le_card_of_surjective
    ((σ.comap M.subtype).act i) (he i)

theorem short_of_prime_normal (h : ρ.Primitive) (hc : GammaHat d G)
    (M : Subgroup ρ.toPerm.range) [M.Normal] (hp : (Nat.card M).Prime) : n ≤ d :=
  le_trans (normal_card ρ h M (mt (Subgroup.eq_bot_iff_card M).mp hp.ne_one))
    (prime_card_le ((class_image ρ hc).subgroup M) hp)

theorem nontrivial (h : ρ.Primitive) : Nontrivial ρ.toPerm.range := by
  have hi := h.nontrivial
  obtain ⟨x, y, hxy⟩ := exists_pair_ne (Fin n)
  obtain ⟨g, hg⟩ := h.range.transitive x y
  refine ⟨⟨1, g, fun e => hxy ?_⟩⟩
  rw [← e, RightAction.act_one] at hg
  exact hg

theorem short_of_nilpotent_image (h : ρ.Primitive) (hc : GammaHat d G)
    [Group.IsNilpotent ρ.toPerm.range] : n ≤ d := by
  have hi := nontrivial ρ h
  obtain ⟨p, hp, hd⟩ := Nat.ne_one_iff_exists_prime_dvd.mp
    (ne_of_gt (Finite.one_lt_card (α := ρ.toPerm.range)))
  obtain ⟨M, he, hm⟩ := Group.IsNilpotent.exists_normal_card_eq_of_dvd_card hd
  exact short_of_prime_normal ρ h hc M (he.symm ▸ hp)

theorem short_of_nilpotent [Group.IsNilpotent G] (h : ρ.Primitive) (hc : GammaHat d G) : n ≤ d := by
  have hi := Group.nilpotent_of_surjective _ ρ.toPerm.rangeRestrict_surjective
  exact short_of_nilpotent_image ρ h hc

end GI.Tables.Image
