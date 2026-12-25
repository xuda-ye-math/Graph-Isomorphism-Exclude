module

public import GITheory.Table.Block.Least
public import GIReduce.Table.Block.Forest

@[expose] public section

/-!
# The deterministic block hierarchy of each orbit

Repeatedly take the least pair closure. The number of classes strictly
decreases until one root remains. Every induced action at a parent is
primitive. The shortness test can be performed before any table queries,
solely from the original generators and row action.
-/

namespace GI.Tables

open GI.Faithful

variable {G : Type} [Group G] {d s n : ℕ}

inductive Hierarchy : {n : ℕ} → RightAction G (Fin n) → Type
  | single (ρ : RightAction G (Fin 1)) : Hierarchy ρ
  | layer {n m : ℕ} {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (p : Layer ρ σ) (primitive : ∀ a, (p.children a).action.Primitive)
      (decrease : m < n) (upper : Hierarchy σ) : Hierarchy ρ

namespace Hierarchy

def build (gens : List G) (hg : listGroup gens = ⊤) :
    {n : ℕ} → (ρ : RightAction G (Fin n)) → 1 ≤ n → ρ.Transitive → Hierarchy ρ
  | 0, _, hn, _ => False.elim ((by decide : ¬ 1 ≤ 0) hn)
  | 1, ρ, _, _ => .single ρ
  | k + 2, ρ, _, ht =>
    let hn : 2 ≤ k + 2 := by omega
    .layer (Least.layer ρ gens hg hn) (Least.primitive ρ gens hg hn ht)
      (Least.decrease ρ gens hn)
      (build gens hg (Least.action ρ gens hg hn) (Least.positive ρ gens hn)
        (Least.transitive ρ gens hg hn ht))
termination_by n _ _ _ => n
decreasing_by exact Least.decrease _ _ _

def asTree (d : ℕ) :
    {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ → Option (Tree d ρ)
  | _, _, .single ρ => some (.single ρ)
  | _, _, .layer p _ hm up =>
    if hd : p.Short d then (asTree d up).map (.layer p hd hm) else none

def Short (d : ℕ) : {n : ℕ} → {ρ : RightAction G (Fin n)} → Hierarchy ρ → Prop
  | _, _, .single _ => True
  | _, _, .layer p _ _ up => p.Short d ∧ Short d up

variable {ρ : RightAction G (Fin n)} (H : Hierarchy ρ)

theorem asTree_iff : (H.asTree d).isSome ↔ H.Short d := by
  induction H with
  | single => exact iff_of_true rfl trivial
  | layer p _ _ up ih =>
    rw [asTree, Short]
    split
    · rw [Option.isSome_map, ih, and_iff_right ‹_›]
    · simp [‹¬ p.Short d›]

theorem short_of_rows (hn : n ≤ d) : H.Short d := by
  induction H with
  | single => trivial
  | layer p _ _ up ih =>
    exact ⟨fun a => le_trans (p.count_le a) hn, ih (le_trans p.parent_count hn)⟩

end Hierarchy

namespace Input

variable (R : Numbered d s G) (t : Tables.Input G)

theorem orbit_positive (i : Fin t.rows) : 1 ≤ (t.orbit R i).rows :=
  List.length_pos_of_mem (Roster.center t.action R.gens R.generated i)

def hierarchy (i : Fin t.rows) : Hierarchy (t.orbit R i).action :=
  Hierarchy.build R.gens R.generated _ (t.orbit_positive R i) (t.orbit_transitive R i)

def shortHierarchy := ∀ i, ((t.hierarchy R i).asTree d).isSome = true

instance : Decidable (t.shortHierarchy R) :=
  inferInstanceAs (Decidable (∀ i, ((t.hierarchy R i).asTree d).isSome = true))

theorem shortHierarchy_iff : t.shortHierarchy R ↔ ∀ i, (t.hierarchy R i).Short d :=
  forall_congr' fun _ => Hierarchy.asTree_iff _

theorem shortHierarchy_of_orbits (h : Orbit.Short R t) : t.shortHierarchy R :=
  (t.shortHierarchy_iff R).mpr fun i => (t.hierarchy R i).short_of_rows (h i)

def forest (h : t.shortHierarchy R) : Forest R t :=
  fun i => ((t.hierarchy R i).asTree d).get (h i)

end Input

end GI.Tables
