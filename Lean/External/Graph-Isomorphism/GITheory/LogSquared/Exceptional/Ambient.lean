module

public import GITheory.LogSquared.Exceptional.Weighted
public import GITheory.Group.Height.Outer.Geck.Bruhat.Ambient

@[expose] public section

/-!
# Passing the outer solvability test to the generated subgroup
-/

noncomputable section
namespace GI.LogSquared.Exceptional
open Subgroup GI.Geck.Bruhat GI.Height.OuterBudget.Opposite

theorem ambient_outer {G : Type} {ι : Type*} [Group G] [Finite ι]
    (D : Datum G ι) [IsMulCommutative D.H] (h : D.Laws)
    (K : Subgroup G) [Finite K] (hN : D.N ≤ K) (hx : ∀ i, D.X i ≤ K)
    {p : ℕ} [Fact p.Prime] (hu : IsPGroup p D.U) (ht : ¬ p ∣ Nat.card D.H)
    (hd : Disjoint D.opposite D.U) (conj : ∃ g ∈ K, conjSub g D.U = D.opposite)
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Finite (F i)] (w : RootWeights D.H D.X F)
    (hs : w.Squares) (hq : ∀ i, 4 ≤ Nat.card (F i))
    (hp : (w.reindex (fun i : {i // D.pos i} => i.val)).Separated)
    (hn : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Separated)
    (cu : (w.reindex (fun i : {i // D.pos i} => i.val)).Coordinates D.U)
    (cv : (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).Coordinates D.opposite)
    (hc : Thin D) (des : Descent D)
    (gen : Subgroup.closure {x : G | ∃ i : D.simple, x ∈ D.X i ∨ x ∈ D.X (D.neg i)} = K) :
    Group.IsSolvable (Simple.Outer K) := by
  let hh := h.H_le.trans hN
  let _ : IsMulCommutative (D.restrict K hN).H :=
    (inferInstance : IsMulCommutative (D.H.subgroupOf K))
  have hu' : IsPGroup p (D.restrict K hN).U := by
    rw [D.restrict_U K hN hx]
    exact hu.of_equiv (subgroupOfEquivOfLe (D.U_le K hx)).symm
  have ht' : ¬ p ∣ Nat.card (D.restrict K hN).H := by
    rw [D.restrict_H,Nat.card_congr (subgroupOfEquivOfLe hh).toEquiv]
    exact ht
  obtain ⟨g,hg,he⟩ := conj
  have hl := D.restrict_laws h K hN hx
  have hg' := D.restrict_generated K hN hx gen
  have he' : Descent (D.restrict K hN) := fun n hn' => des (subgroupOfEquivOfLe hN n) hn'
  refine weighted_outer (D.restrict K hN) (w.inSubgroup K hh hx) ?_ ?_
    (walls_of_laws _ hl) ((D.restrict K hN).cells hl hg') he' hu' ht'
    (D.restrict_disjoint K hN hx hd) ⟨_,D.restrict_opposite_conj K hN hx ⟨g,hg⟩ he⟩
    (w.squares_subgroup K hh hx hs) hq ?_ ?_ hc hg'
  · exact (w.reindex (fun i : {i // D.pos i} => i.val)).separated_subgroup K hh
      (fun i => hx i.val) hp
  · exact (w.reindex (fun i : {i // ¬ D.pos i} => i.val)).separated_subgroup K hh
      (fun i => hx i.val) hn
  · rw [D.restrict_U K hN hx]
    exact cu.inSubgroup K hh (fun i : {i // D.pos i} => hx i.val) (D.U_le K hx)
  rw [D.restrict_opposite K hN hx]
  exact cv.inSubgroup K hh (fun i : {i // ¬ D.pos i} => hx i.val) (D.opposite_le K hx)

end GI.LogSquared.Exceptional
end

