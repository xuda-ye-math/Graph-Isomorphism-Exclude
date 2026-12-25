module

public import GIReduce.Abelian.Types.Test
public import GITheory.Abelian.Types.Support

@[expose] public section

/-!
# Computing all supporters

One row of constraints is prepared for each original slot. The image of
the returned support set under the slot action follows the label action.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M}
    {s : List G} [Fintype I] [DecidableEq F] [Finite M] [Finite V]
    (L : Layer σ ρ (listGroup s) I) (c : Coordinates F M) (d : Coordinates F V)

structure Rows (L : Layer σ ρ (listGroup s) I) where
  xs : I → List M
  spans : ∀ i, rowSpan F (xs i) = L.piece i

variable (X : L.Rows)

def supporters (a : Index ρ (listGroup s)) : Finset I :=
  Finset.univ.filter fun i => supported σ ρ s c d (X.xs i) a

theorem mem_supporters (hs : Semisimple ρ (listGroup s))
    (a : Index ρ (listGroup s)) (i : I) :
    i ∈ L.supporters c d X a ↔ Occurs σ (L.piece i) a := by
  have hi := L.stable i
  rw [← X.spans] at hi
  simp only [supporters,Finset.mem_filter,Finset.mem_univ,true_and,
    supported_iff σ ρ s c d (X.xs i) a hs hi,X.spans]

theorem count (hs : Semisimple ρ (listGroup s)) (a : Index ρ (listGroup s)) :
    (L.supporters c d X a).card = Nat.card (L.Support a) := by
  classical
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext i
  simp only [L.mem_supporters c d X hs,Finset.mem_filter,Finset.mem_univ,true_and]

variable [(listGroup s).Normal]

theorem mem_move (hs : ρ.Simple) (a : Index ρ (listGroup s)) (i : I) (g : G) :
    i ∈ L.supporters c d X a ↔
      L.slots.act i g ∈ L.supporters c d X ((action ρ (listGroup s)).act a g) := by
  have h := semisimple_normal hs (listGroup s)
  rw [L.mem_supporters c d X h,L.mem_supporters c d X h,L.transport h a i g]

theorem count_weight (hs : ρ.Simple) (a : Index ρ (listGroup s)) (w : ℕ) :
    0 < (L.supporters c d X a).card ∧
    (L.supporters c d X a).card * Nat.card (Index ρ (listGroup s)) * degree a * w ≤
      ∑ i, finrank F (L.piece i) * w := by
  rw [L.count c d X (semisimple_normal hs (listGroup s))]
  exact ⟨L.support_pos a,L.weighted hs a w⟩

end GI.Abelian.Types.Layer
