module

public import Isomorphism.LogSquared.ClassRAM.Lookup
public import GIReduce.LogSquared.Tables.Dispatch

@[expose] public section

/-! # Exact shape of the tree returned below the group-order cutoff -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ClassPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.ShortBase

variable {α : Type} {Γ : Formula.Context α}

open CosetPlay

variable {G : Type} [Group G] [DecidableEq G] {m B E d : ℕ}
    (A : Star.Listing G) {τ : RightAction G (Fin m)} {i : Fin m}

structure Shape (r : Star.Refinement τ i B E) : Prop where
  short : ShortClass.Has G B
  leaf : r.last.group = ⊥
  path : Path A (Star.ShortBase.marker A B) (links r.chain)

variable [Finite G] [IsSimpleGroup G] [Group.IsPerfect G]
    (τ : RightAction G (Fin m)) (i : Fin m)

theorem basic (h : ShortClass.Has G B) (he : Nat.card G ≤ E) :
    Shape A (tree A τ i h he) := by
  refine ⟨h,terminal _ A (fits A B h).1,⟨?_⟩⟩
  exact trace A (action (Star.ShortBase.marker A B)) (fits A B h).2 (points (Star.ShortBase.marker A B) A)

theorem dispatched (main : GI.CFSG) (ha : ¬ GI.Simple.NaturalAlternating G) (hd : EmbedsSym d G)
    (hc : d^Models.orderPower ≤ B) (ht : τ.Transitive) (hn : B < m)
    (more : E < Nat.card G → Star.Found A → Star.Refinement τ i B E) (he : Nat.card G ≤ E) :
    Shape A (Star.dispatch A τ i main ha hd hc ht hn more) := by
  unfold Star.dispatch
  rw [dite_eq_left ((Star.distinct_size A).le.trans he)]
  obtain ⟨x,hx,h⟩ := ShortClass.classified main hd
  exact basic A τ i (B := B) ⟨x,hx,h.trans hc⟩ he

end GI.LogSquared.Wide.Wire.ClassPlay
end
