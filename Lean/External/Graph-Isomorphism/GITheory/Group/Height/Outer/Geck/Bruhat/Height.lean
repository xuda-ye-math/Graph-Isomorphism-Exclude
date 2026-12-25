module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Pair
public import GITheory.Group.Height.Outer.Geck.Torus.Height

@[expose] public section

/-!
# Outer height from Bruhat data and torus characters

The pair stabilizer maps onto the outer group. Its elements preserve
the opposite as well. Torus coordinates on each side recover a
permutation of the whole root family with metabelian kernel.
-/

namespace GI.Geck.Bruhat.Datum

open GI.Height.OuterBudget

variable {G : Type} {ι : Type*} [Group G] [Finite G] [Finite ι]
  (D : Datum G ι) [IsMulCommutative D.H] (h : D.Laws)
  {p : ℕ} [Fact p.Prime] (hu : IsPGroup p D.U) (ht : ¬ p ∣ Nat.card D.H)
  (hd : Disjoint D.opposite D.U) (conj : ∃ g, conjSub g D.U = D.opposite)
  {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Finite (F i)] (w : RootWeights D.H D.X F)
  (hs : w.Squares) (hq : ∀ i, 4 ≤ Nat.card (F i))
  (hp : (w.reindex (fun i : {i // D.pos i} => i.val)).Separated)
  (hn : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Separated)
  (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
  (cv : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Coordinates D.opposite)
  (hc : Nat.card ι ≤ 240)

include h hu ht hd conj hs hq hp hn cu cv hc

theorem low_of_cells (cells : D.Cells) (gen : (⨆ i, D.X i) = ⊤) : Low G := by
  have sep := D.separated_of_weights w hd
  exact w.low_pair D.pos hs hp hn cu cv gen (D.pair_opposite w h sep cells conj hd hs hq cu)
    (D.pair_onto h sep cells hu ht) hc

theorem low (gen : D.Generated) : Low G :=
  D.low_of_cells h hu ht hd conj w hs hq hp hn cu cv hc (D.cells h gen) (D.generation gen)

end GI.Geck.Bruhat.Datum
