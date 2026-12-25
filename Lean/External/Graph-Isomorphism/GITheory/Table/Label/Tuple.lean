module

public import GITheory.Table.Label.Clusters

@[expose] public section

/-!
# Bounding a tuple orbit inside one cluster

Use the tuple of all active points as a single object. Its stabilizer
fixes the active points individually. When the active set lies in one
cluster, every reached tuple is the restriction of a permutation from
the image of that cluster stabilizer.
-/

namespace GI.Tables.Label

open GI.Sift

variable {H : Type} [Group H] {n m b : ℕ} {M : Subgroup H} {σ : RightAction H (Fin m)}

def tuple (ρ : RightAction H (Fin n)) (A : Finset (Fin n)) : RightAction H (A → Fin n) where
  act y g := fun i => ρ.act (y i) g
  act_one y := funext fun i => ρ.act_one (y i)
  act_mul y g h := funext fun i => ρ.act_mul (y i) g h

theorem tuple_fixed (ρ : RightAction H (Fin n)) (A : Finset (Fin n)) :
    (tuple ρ A).stabilizer Subtype.val = ρ.atPoints A := by
  ext g
  rw [RightAction.mem_stabilizer,ρ.mem_atPoints]
  exact ⟨fun h x hx => congrFun h ⟨x,hx⟩, fun h => funext fun i => h i i.property⟩

variable {ρ : RightAction H (Fin n)} {A : Finset (Fin n)} (p : Layer ρ σ)

theorem inside_one (ha : 1 ≤ A.card) (hc : (A.image p.parent).card ≤ 1) :
    ∃ j : Fin m, ∀ x ∈ A, p.parent x = j := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ha
  exact ⟨p.parent x, fun y hy => Finset.card_le_one.mp hc
    _ (Finset.mem_image_of_mem _ hy) _ (Finset.mem_image_of_mem _ hx)⟩

theorem subset_cluster {j : Fin m} (hj : ∀ x ∈ A, p.parent x = j) :
    A.card ≤ (p.children j).points.length := by
  rw [← List.toFinset_card_of_nodup (p.children j).distinct]
  exact Finset.card_le_card fun x hx => List.mem_toFinset.mpr ((p.mem_children j x).mpr (hj _ hx))

theorem Preserves.cluster {j : Fin m} (h : Preserves ρ M A)
    (ha : 1 ≤ A.card) (hj : ∀ x ∈ A, p.parent x = j) : M ≤ σ.stabilizer j := by
  obtain ⟨x,hx⟩ := Finset.card_pos.mp ha
  intro g hg
  have he := p.respects x g
  rw [hj _ (h.act_mem hx hg),hj _ hx] at he
  exact he.symm

theorem Preserves.tuple_cap (h : Preserves ρ M A) (m' : Name M)
    (ha : 1 ≤ A.card) {j : Fin m} (hj : ∀ x ∈ A, p.parent x = j)
    (hb : Nat.card (p.children j).action.toPerm.range ≤ b) :
    Capped m' (tuple ρ A) Subtype.val b := by
  classical
  let r := p.children j
  choose index he using fun i : A => p.child_index j (hj _ i.property)
  let restrict := fun z : r.action.toPerm.range =>
    fun i : A => r.atRow (z.val⁻¹ (index i))
  let := Fintype.ofFinite r.action.toPerm.range
  intro k
  apply le_trans _ hb
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  apply le_trans _ (Finset.card_image_le (f := restrict))
  apply Finset.card_le_card
  intro y hy
  obtain ⟨g,hg,rfl⟩ := (mem_reached _ _ _).mp hy
  have hm : g ∈ M := m'.generated ▸ stages_inside _ _ _ _ _ hg
  let g' : σ.stabilizer j := ⟨g,h.cluster p ha hj hm⟩
  refine Finset.mem_image.mpr ⟨⟨r.action.toPerm g',g',rfl⟩,Finset.mem_univ _,?_⟩
  funext i
  change r.atRow ((r.action.toPerm g')⁻¹ (index i)) = ρ.act i g
  rw [r.action.inv_toPerm_apply,r.equivariant,RightAction.comap_act]
  exact congrArg (fun x => ρ.act x g) (he i)

end GI.Tables.Label
