module

public import GITheory.Group.Simple.Orbits
public import GITheory.Group.Simple.Conjugation
public import Mathlib.GroupTheory.Perm.Cycle.Type

@[expose] public section

/-!
# Abelian normal subgroups of a primitive group

Such a subgroup, if nontrivial, is regular, is its own centralizer
and is minimal normal. The elements of any fixed prime order together
with the identity form a nontrivial normal subgroup, so one prime
annihilates the entire group.
-/

namespace GI

variable {G X : Type*} [Group G] {M : Subgroup G} [M.Normal] [IsMulCommutative M]

namespace RightAction.Primitive

variable {ρ : RightAction G X} (h : ρ.Primitive) (hf : Function.Injective ρ.toPerm)
    (hne : M ≠ ⊥)
include h hf hne

theorem abelian_card : Nat.card M = Nat.card X := by
  obtain ⟨a⟩ := h.nontrivial.to_nonempty
  have ht := h.normal_transitive hf M hne
  let f := fun m : M => ρ.act a m.val
  have hi : Function.Injective f := fun u v he =>
    Subtype.ext ((free_commutative hf ht a).unique u.property v.property he)
  have hs : Function.Surjective f := ht a
  exact Nat.card_congr (Equiv.ofBijective _ ⟨hi,hs⟩)

theorem abelian_centralizer : Subgroup.centralizer (M : Set G) = M := by
  obtain ⟨a⟩ := h.nontrivial.to_nonempty
  have ht := h.normal_transitive hf M hne
  have hle : M ≤ Subgroup.centralizer (M : Set G) :=
    Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance
  refine le_antisymm ?_ hle
  intro g hg
  obtain ⟨x,hx⟩ := ht a (ρ.act a g)
  exact (free_centralizer hf ht a).unique (hle x.property) hg hx ▸ x.property

theorem abelian_minimal : MinimalNormal M := by
  refine ⟨hne,?_⟩
  intro K hK hle
  by_cases hk : K = ⊥
  · exact Or.inl hk
  right
  refine le_antisymm hle ?_
  obtain ⟨a⟩ := h.nontrivial.to_nonempty
  have ht := h.normal_transitive hf M hne
  intro g hg
  obtain ⟨x,hx⟩ := h.normal_transitive hf K hk a (ρ.act a g)
  exact (free_commutative hf ht a).unique (hle x.property) hg hx ▸ x.property

end RightAction.Primitive

namespace MinimalNormal

theorem prime_exponent [Finite G] (h : MinimalNormal M) :
    ∃ p : ℕ, p.Prime ∧ ∀ x : M, x^p = 1 := by
  have : Nontrivial M := (Subgroup.nontrivial_iff_ne_bot _).mpr h.nontrivial
  obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card (α := M)).ne'
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := exists_prime_orderOf_dvd_card' (G := M) p hdiv
  let K : Subgroup G := {
    carrier := {a | a ∈ M ∧ a^p = 1}
    one_mem' := ⟨M.one_mem,one_pow _⟩
    mul_mem' := by
      rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
      have hc : Commute a b := Subgroup.mem_centralizer_iff.mp
        (Subgroup.le_centralizer_iff_isMulCommutative.mpr inferInstance hb) _ ha
      exact ⟨M.mul_mem ha hb,by rw [hc.mul_pow,ha',hb',one_mul]⟩
    inv_mem' := by
      rintro a ⟨ha,ha'⟩
      exact ⟨M.inv_mem ha,by rw [inv_pow,ha',inv_one]⟩ }
  have hn : K.Normal := by
    constructor
    rintro a ⟨ha,ha'⟩ g
    exact ⟨Subgroup.Normal.conj_mem _ ha _,by
      rw [conj_pow,ha',mul_one,mul_inv_cancel]⟩
  have hK : K ≠ ⊥ := by
    intro he
    have hm : x.val ∈ K :=
      ⟨x.property,congrArg Subtype.val (show x^p = 1 by rw [← hx,pow_orderOf_eq_one])⟩
    rw [he,Subgroup.mem_bot] at hm
    have hu : x = 1 := Subtype.ext hm
    rw [hu,orderOf_one] at hx
    exact hp.ne_one hx.symm
  have he := (h.minimal K hn (fun _ ha => ha.1)).resolve_left hK
  exact ⟨p,hp,fun y => Subtype.ext (show y.val ∈ K from he.symm ▸ y.property).2⟩

end MinimalNormal

end GI
