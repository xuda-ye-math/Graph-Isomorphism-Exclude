module

public import GITheory.Vector.Source.Transitive.Block
public import GITheory.Vector.Source.Transitive.Visible
public import GITheory.Vector.Source.Transitive.Abelian
public import GITheory.Vector.Source.Transitive.Power

@[expose] public section

/-!
# Simultaneous simple quotients of a transitive permutation group

Induct on the permutation degree, allowing actions with kernel when the
given quotient kills that kernel. In a primitive faithful image, first
test a minimal normal subgroup and its centralizer. The remaining
quotient comes from a smaller conjugacy class or the simple positions
and one outer coordinate.
-/

namespace GI.Vector.Source

open RightAction Simple Function

variable {c : ℕ}

private theorem primitive {G X : Type} [Group G] [Finite G] [Finite X]
    {ρ : RightAction G X} (hc : 1 ≤ c) (outer : OuterSections c)
    (h : ρ.Primitive) (hf : Injective ρ.toPerm) (ih : Smaller (Nat.card X) c)
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]
    (f : G →* ∀ i, T i) (hs : Surjective f) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) := by
  have := h.nontrivial
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  obtain ⟨g,hg⟩ := h.transitive x y
  have : Nontrivial G := ⟨g,1,fun he => hxy (by rw [← hg,he,ρ.act_one])⟩
  obtain ⟨M,_,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup G) top_ne_bot
  have hpow : Nat.card X ^ 2 ≤ Nat.card X ^ (2*c) :=
    Nat.pow_le_pow_right Nat.card_pos (by omega)
  by_cases hM : M ≤ f.ker
  · by_cases ha : IsMulCommutative M
    · exact abelian h hf hm ih f hs hM
    by_cases hZ : Subgroup.centralizer (M : Set G) ≤ f.ker
    · obtain ⟨S,_,_,_,_,I,_,_,⟨e⟩⟩ := hm.power ha
      exact power outer h hf hm e ih f hs hM hZ
    have hz := minimal_centralizer h hf (h.normal_transitive hf M hm.nontrivial)
      (fun he => hZ (he.le.trans bot_le))
    exact (visible h hf hz hs hZ).trans hpow
  exact (visible h hf hm hs hM).trans hpow

private theorem step {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X]
    (hc : 1 ≤ c) (outer : OuterSections c) (ρ : RightAction G X)
    (ht : ρ.Transitive) (ih : Smaller (Nat.card X) c) : Bound ρ c := by
  intro ι _ T _ _ _ _ f hs hk
  rcases isEmpty_or_nonempty ι with he|he
  · rw [Fintype.prod_empty]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨i⟩ := he
  have hk' : ρ.toPerm.ker ≤ (coord f i).ker :=
    fun _ hx => congrFun (MonoidHom.mem_ker.mp (hk hx)) i
  rcases primitive_or_partition _ (coord_surjective hs i) hk' with h|⟨r,hr,hb,hu⟩
  · obtain ⟨q,hq,_⟩ := descend_range ρ.toPerm f hs hk
    apply primitive hc outer h.range _ ih q hq
    rw [toPerm_ofPerm]
    exact ρ.toPerm.range.subtype_injective
  exact imprimitive ht hr hb hu ih f hs hk

theorem action {G X : Type} [Group G] [Finite G] [Finite X] [Nonempty X]
    (hc : 1 ≤ c) (outer : OuterSections c) (ρ : RightAction G X)
    (ht : ρ.Transitive) : Bound ρ c := by
  apply step hc outer ρ ht
  intro H Y _ _ _ _ σ hσ hl
  exact action hc outer σ hσ
termination_by Nat.card X
decreasing_by exact hl

variable {G : Type*} [Group G] {X : Type} [Finite X] [Nonempty X]
    {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)] [∀ i, Finite (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)]

theorem transitive_image (hc : 1 ≤ c) (outer : OuterSections c)
    (π : G →* Equiv.Perm X) (ht : ∀ x y, ∃ g, π g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) (hk : π.ker ≤ f.ker) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) := by
  obtain ⟨q,hq,_⟩ := descend_range π f hf hk
  let ρ := ofPerm π.range.subtype
  have hρ : ρ.Transitive := by
    intro x y
    obtain ⟨g,hg⟩ := ht y x
    exact ⟨π.rangeRestrict g,(π g).symm_apply_eq.mpr hg.symm⟩
  apply action hc outer ρ hρ q hq
  rw [show ρ.toPerm = π.range.subtype from toPerm_ofPerm _,
    MonoidHom.ker_eq_bot _ π.range.subtype_injective]
  exact bot_le

theorem transitive_of_order (hc : 1 ≤ c) (outer : OuterOrder.{0} c)
    (π : G →* Equiv.Perm X) (hπ : Injective π) (ht : ∀ x y, ∃ g, π g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ (2*c) :=
  transitive_image hc (.of_order outer) π ht f hf ((π.ker_eq_bot hπ).le.trans bot_le)

/-- The transitive source bound with the classical solvability hypothesis. -/
theorem transitive (outer : OuterSolvable.{0})
    (π : G →* Equiv.Perm X) (hπ : Injective π) (ht : ∀ x y, ∃ g, π g x = y)
    (f : G →* ∀ i, T i) (hf : Surjective f) :
    ∏ i, minIndex (T i) ≤ Nat.card X ^ 2 :=
  transitive_image (le_refl 1) (.of_solvable outer) π ht f hf ((π.ker_eq_bot hπ).le.trans bot_le)

end GI.Vector.Source
