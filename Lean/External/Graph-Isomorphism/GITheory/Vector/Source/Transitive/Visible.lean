module

public import GITheory.Vector.Source.Transitive.Products

@[expose] public section

/-!
# A quotient detecting a minimal normal subgroup

If one simple coordinate detects a minimal normal subgroup, its
restriction there is injective. The coordinate kernel centralizes the
minimal normal subgroup and therefore acts freely. All other coordinates
together are a quotient of this kernel. This also covers a nontrivial
centralizer in the primitive case, since that centralizer itself is
minimal normal.
-/

namespace GI.Vector.Source

open RightAction Simple Subgroup Function

variable {G X : Type} [Group G] {ρ : RightAction G X}
    {M : Subgroup G} [M.Normal]

theorem minimal_centralizer (h : ρ.Primitive) (hf : Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (hn : centralizer (M : Set G) ≠ ⊥) :
    MinimalNormal (centralizer (M : Set G)) := by
  refine ⟨hn,?_⟩
  intro K hK hle
  by_cases he : K = ⊥
  · exact Or.inl he
  refine Or.inr (le_antisymm hle ?_)
  obtain ⟨x⟩ := h.nontrivial.to_nonempty
  intro g hg
  obtain ⟨k,hk⟩ := h.normal_transitive hf K he x (ρ.act x g)
  exact (free_centralizer hf ht x).unique (hle k.property) hg hk ▸ k.property

private theorem kernel_card [Finite X] (hf : Injective ρ.toPerm)
    (ht : (ρ.comap M.subtype).Transitive) (hm : MinimalNormal M)
    (x : X) {S : Type} [Group S] (p : G →* S) (hp : ¬ M ≤ p.ker) :
    Nat.card p.ker ≤ Nat.card X := by
  have hle : p.ker ≤ centralizer (M : Set G) := by
    apply commutator_eq_bot_iff_le_centralizer.mp
    apply bot_unique
    rw [← (hm.inf_eq_bot_or_le (N := p.ker)).resolve_right hp,inf_comm]
    exact commutator_le_inf _ _
  have hu := free_centralizer hf ht x
  exact Nat.card_le_card_of_injective (fun g : p.ker => ρ.act x g.val)
    (fun a b h => Subtype.ext (hu.unique (hle a.property) (hle b.property) h))

variable {ι : Type} [Fintype ι] {T : ι → Type} [∀ i, Group (T i)]
    [∀ i, Finite (T i)] [∀ i, IsSimpleGroup (T i)]

private theorem omit_one [Finite G] {f : G →* ∀ i, T i} (hs : Surjective f) (i : ι) :
    ∏ j, minIndex (T j) ≤ minIndex (T i) * Nat.card (coord f i).ker := by
  classical
  let P : ι → Prop := fun j => j = i
  let Q : ι → Prop := fun j => ¬ P j
  have hs' : Surjective ((project f Q).comp (coord f i).ker.subtype) := by
    intro t
    obtain ⟨x,hx⟩ := hs (fun j => if h : Q j then t ⟨j,h⟩ else 1)
    have hi : x ∈ (coord f i).ker := by
      change f x i = 1
      simp [hx,Q,P]
    refine ⟨⟨x,hi⟩,funext fun j => ?_⟩
    change f x j.val = _
    simp [hx,j.property]
  let _ : Fintype (Subtype P) := Subtype.fintype P
  have : Subsingleton (Subtype P) :=
    ⟨fun a b => Subtype.ext ((show a.val = i from a.property).trans b.property.symm)⟩
  rw [← Fintype.prod_subtype_mul_prod_subtype P]
  exact Nat.mul_le_mul (Fintype.prod_subsingleton (fun j : Subtype P => minIndex (T j.val))
    ⟨i,rfl⟩).le (product_le_card hs')

theorem visible [Finite G] [Finite X] (h : ρ.Primitive) (hf : Injective ρ.toPerm)
    (hm : MinimalNormal M) {f : G →* ∀ i, T i} (hs : Surjective f)
    (hv : ¬ M ≤ f.ker) : ∏ i, minIndex (T i) ≤ Nat.card X ^ 2 := by
  obtain ⟨i,hi⟩ := not_forall.mp (mt (le_ker (f := f) (H := M)) hv)
  obtain ⟨x⟩ := h.nontrivial.to_nonempty
  have ht := h.normal_transitive hf M hm.nontrivial
  have hb := kernel_card hf ht hm x (coord f i) hi
  have he : IsSection (Equiv.Perm X) (T i) :=
    IsSection.of_maps ρ.toPerm hf (coord f i) (coord_surjective hs i)
  rw [pow_two]
  exact (omit_one hs i).trans
    (Nat.mul_le_mul (minIndex_le_of_embedsSym (he.embedsSym_perm le_rfl)) hb)

end GI.Vector.Source
