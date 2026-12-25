module

public import GITheory.Table.Block.Image
public import GITheory.Table.LayerWreath

@[expose] public section

/-!
# Full matches from a list of child permutations

For each candidate permutation take the intersection of all entries at its
chosen point pairs. The moves condition forces any common member to induce
that same permutation. Exhausting the image therefore covers exactly the
block entry. Its rectangle law justifies merging all successful branches.
-/

namespace GI.Tables.Layer

variable {G : Type} [Group G] {n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (p : Layer ρ σ) (a : Fin m) (T : Table G (Fin n)) (u : G)

def branch (z : σ.stabilizer a) : Set G :=
  {g | ∀ i, g ∈ T ((p.children a).atRow i) (ρ.act ((p.children a).atRow i) (z.val * u))}

theorem branch_subset (ht : Compatible ρ T) (z : σ.stabilizer a) :
    p.branch a T u z ⊆ p.table T a (σ.act a u) := by
  intro g hg
  have he (i : (p.children a).Index) :
      ρ.act ((p.children a).atRow i) g = ρ.act ((p.children a).atRow i) (z.val * u) :=
    ht.moves (hg i)
  rw [p.table_iff]
  constructor
  · let i : (p.children a).Index := ⟨0, p.positive a⟩
    have eq := congrArg p.parent (he i)
    have hz : σ.act a z.val = a := z.property
    rwa [p.respects, p.respects, p.parent_at, σ.act_mul, hz] at eq
  · intro x hx
    obtain ⟨i, rfl⟩ := p.child_index a hx
    rw [he]
    exact hg i

theorem branches (ht : Compatible ρ T) {l : List (σ.stabilizer a)}
    (h : Image.Covers (p.children a).action l) :
    (⋃ z ∈ l, p.branch a T u z) = p.table T a (σ.act a u) := by
  apply Set.Subset.antisymm
  · intro g hg
    obtain ⟨z, _, hz⟩ := Set.mem_iUnion₂.mp hg
    exact p.branch_subset a T u ht z hz
  intro g hg
  obtain ⟨hm, hall⟩ := (p.table_iff _ _ _ _).mp hg
  let z : σ.stabilizer a := ⟨g * u⁻¹, by
    rw [RightAction.mem_stabilizer, σ.act_mul, hm, σ.act_inv]⟩
  obtain ⟨r, hr, hh⟩ := h z
  refine Set.mem_iUnion₂.mpr ⟨r, hr, fun i => ?_⟩
  have he := congrArg (p.children a).atRow (hh i)
  rw [(p.children a).equivariant, (p.children a).equivariant] at he
  have he' : ρ.act ((p.children a).atRow i) r.val = ρ.act ((p.children a).atRow i) z.val := he
  rw [ρ.act_mul, he', ← ρ.act_mul, show z.val * u = g from inv_mul_cancel_right _ _]
  exact hall _ (p.parent_at a i)

theorem branches_closed (ht : Compatible ρ T) {l : List (σ.stabilizer a)}
    (h : Image.Covers (p.children a).action l) :
    TernaryClosed (⋃ z ∈ l, p.branch a T u z) := by
  rw [p.branches a T u ht h]
  exact (p.compatible ht).ternary.entry _ _

end GI.Tables.Layer
