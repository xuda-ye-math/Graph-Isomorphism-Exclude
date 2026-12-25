module

public import GITheory.Group.Height.Outer.Geck.Bruhat.Height

@[expose] public section

/-!
# Height when a decomposition is known separately

The argument after the decomposition uses only the signed permutation
action of N and its stabilizer on the positive system. It is independent
of the choice of simple roots. We forget that choice when applying the
result for given cells. Generation by the full root family remains an
explicit hypothesis.
-/

namespace GI.Geck.Bruhat.Datum

open GI.Height.OuterBudget

variable {G ι : Type*} [Group G] (D : Datum G ι)

structure ActionLaws : Prop where
  involutive : Function.Involutive D.neg
  sign : ∀ i, D.pos (D.neg i) ↔ ¬ D.pos i
  H_le : D.H ≤ D.N
  kernel : ∀ n : D.N, D.σ n = 1 ↔ n.val ∈ D.H
  perm_neg : ∀ n : D.N, ∀ i, D.σ n (D.neg i) = D.neg (D.σ n i)
  action : ∀ n : D.N, ∀ i, conjSub n.val (D.X i) = D.X (D.σ n i)
  stabilizer : ∀ n : D.N, (∀ i, D.pos i → D.pos (D.σ n i)) → n.val ∈ D.H

theorem action_laws (h : D.Laws) : D.ActionLaws :=
  ⟨h.involutive,h.sign,h.H_le,h.kernel,h.perm_neg,h.action,h.stabilizer⟩

def forgetSimple : Datum G ι :=
  { D with simple := ∅, rep := fun i => False.elim i.property }

theorem laws_of_action (h : D.ActionLaws) : D.forgetSimple.Laws where
  involutive := h.involutive
  sign := h.sign
  H_le := h.H_le
  kernel := h.kernel
  perm_neg := h.perm_neg
  action := h.action
  stabilizer := h.stabilizer
  simple_pos i := False.elim i.property
  flip i := False.elim i.property
  preserve i := False.elim i.property
  support i := False.elim i.property
  rank_one i := False.elim i.property

theorem normalizer_of_action (h : D.ActionLaws) (sep : D.Separated) (cells : D.Cells) :
    Subgroup.normalizer D.U = D.B :=
  D.forgetSimple.normalizer_U_of_cells (D.laws_of_action h) sep cells

theorem unique_opposite_of_action (h : D.ActionLaws) (sep : D.Separated)
    (abelian : ∀ a ∈ D.H, ∀ b ∈ D.H, a*b = b*a)
    (fixed : ∀ x ∈ D.U, (∀ t ∈ D.H, t*x = x*t) → x = 1)
    (cells : D.Cells) (g : G) (hd : Disjoint (conjSub g D.U) D.U)
    (hs : D.H ≤ Subgroup.normalizer (conjSub g D.U)) : conjSub g D.U = D.opposite :=
  D.forgetSimple.unique_opposite_of_cells (D.laws_of_action h) sep abelian fixed cells g hd hs

theorem low_of_action {G : Type} [Group G] [Finite G] [Finite ι]
    (D : Datum G ι) [IsMulCommutative D.H] (h : D.ActionLaws)
    {p : ℕ} [Fact p.Prime] (hu : IsPGroup p D.U) (ht : ¬ p ∣ Nat.card D.H)
    (hd : Disjoint D.opposite D.U) (conj : ∃ g, conjSub g D.U = D.opposite)
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Finite (F i)] (w : RootWeights D.H D.X F)
    (hs : w.Squares) (hq : ∀ i, 4 ≤ Nat.card (F i))
    (hp : (w.reindex (fun i : {i // D.pos i} => i.val)).Separated)
    (hn : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Separated)
    (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
    (cv : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Coordinates D.opposite)
    (hc : Nat.card ι ≤ 240) (cells : D.Cells) (gen : (⨆ i, D.X i) = ⊤) : Low G := by
  let _ : IsMulCommutative D.forgetSimple.H := (inferInstance : IsMulCommutative D.H)
  exact D.forgetSimple.low_of_cells (D.laws_of_action h) hu ht hd conj w hs hq hp hn cu cv hc cells gen

end GI.Geck.Bruhat.Datum
