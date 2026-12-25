module

public import GITheory.Table.Roster
public import GITheory.Table.Blocks

@[expose] public section

/-!
# An equivariant layer of blocks

Each point has one parent. Equivariance and surjectivity give an explicit
nonempty fiber at every parent, and the point action restricted to its
setwise stabilizer. The block table records the full transporter and all
constraints below the source parent.
-/

namespace GI.Tables

variable {G : Type} [Group G] {n m : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

structure Layer (ρ : RightAction G (Fin n)) (σ : RightAction G (Fin m)) where
  parent : Fin n → Fin m
  covers : Function.Surjective parent
  respects : ∀ x g, parent (ρ.act x g) = σ.act (parent x) g

namespace Layer

variable (p : Layer ρ σ) (a : Fin m)

def fiber : Set (Fin n) := {x | p.parent x = a}

theorem fiber_injective : Function.Injective p.fiber := by
  intro a b e
  obtain ⟨x, hx⟩ := p.covers a
  exact hx.symm.trans (show x ∈ p.fiber b from e ▸ (show x ∈ p.fiber a from hx))

theorem fiber_moves (g : G) : p.fiber (σ.act a g) = ρ.onSets.act (p.fiber a) g := by
  ext x
  rw [ρ.mem_act_set_iff]
  change p.parent x = _ ↔ p.parent (ρ.act x g⁻¹) = _
  rw [p.respects, σ.act_eq_iff, inv_inv, eq_comm]

def table (T : Table G (Fin n)) : Table G (Fin m) := blockTable ρ T p.fiber

theorem compatible {T : Table G (Fin n)} (h : Compatible ρ T) : Compatible σ (p.table T) :=
  h.blocks _ _ p.fiber_injective p.fiber_moves

theorem solutions (T : Table G (Fin n)) :
    Matches σ (p.table T) = Matches ρ T :=
  matches_blocks _ _ p.fiber_moves (fun i => ⟨p.parent i, rfl⟩)

theorem table_iff (T : Table G (Fin n)) (b : Fin m) (g : G) :
    g ∈ p.table T a b ↔ σ.act a g = b ∧ ∀ x, p.parent x = a → g ∈ T x (ρ.act x g) := by
  change ρ.onSets.act (p.fiber a) g = p.fiber b ∧ _ ↔ _
  rw [← p.fiber_moves, p.fiber_injective.eq_iff]
  rfl

def children : Roster (ρ.comap (σ.stabilizer a).subtype) where
  points := (List.finRange n).filter fun x => decide (p.parent x = a)
  distinct := (List.nodup_finRange n).filter _
  closed := by
    intro x hx g
    simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx ⊢
    rw [RightAction.comap_act, p.respects, hx]
    exact g.property

theorem mem_children (x : Fin n) : x ∈ (p.children a).points ↔ p.parent x = a := by
  simp [children]

theorem count_le : (p.children a).points.length ≤ n := by
  rw [children]
  exact le_trans (List.length_filter_le _ _) List.length_finRange.le

theorem positive : 1 ≤ (p.children a).points.length := by
  obtain ⟨x, hx⟩ := p.covers a
  exact List.length_pos_of_mem ((p.mem_children a _).mpr hx)

theorem parent_at (i : (p.children a).Index) :
    p.parent ((p.children a).atRow i) = a :=
  (p.mem_children a _).mp ((p.children a).atRow_mem i)

theorem child_index {x : Fin n} (hx : p.parent x = a) :
    ∃ i, (p.children a).atRow i = x := List.get_of_mem ((p.mem_children a _).mpr hx)

include p in
theorem parent_count : m ≤ n := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective _ p.covers

end Layer

end GI.Tables
