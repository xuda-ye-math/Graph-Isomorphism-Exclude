module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Outer.Index

@[expose] public section

/-!
# Restricting ordered masks, cutting the source and locating a singleton
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

open Formula Image Mixed.Cover
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Replay (receipts wrap)
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.LabelScheme GI.Position.Equalizer

namespace Mask

theorem initial (B : Board) (P : Finset B.X) (m : ℕ) :
    B.image (B.d.first P m) = (GI.Tables.Label.order B.n).first (B.image P) m := by
  have e := Ordered.first B.d (B.image P) m
  rw [B.recover] at e
  rw [e]
  ext i
  rw [B.member]
  simp [Board.slot]
  rfl

variable {α β : Type} {Γ : Context α} {Δ : Context β} {A : α → Board}
    {I J : ∀ i, Finset (A i).X} {l : ∀ i, List (Finset (A i).X)}

theorem univ (n : Num Γ (fun i => (A i).n)) :
    Shown Γ A (fun _ => Finset.univ) := by
  apply Listed.Spread.encode n
  apply Word.congr (SetWord.full n)
  intro i
  have e : (A i).image Finset.univ = Finset.univ := by
    ext
    simp only [Board.member,Finset.mem_univ]
  dsimp only
  rw [e]

theorem empty (n : Num Γ (fun i => (A i).n)) :
    Shown Γ A (fun _ => ∅) := by
  apply Listed.Spread.encode n
  apply SetWord.make n
  apply (Num.const _ 0).congr
  intro z
  exact (bit_false (by rw [Board.member]; exact Finset.notMem_empty _)).symm

theorem diff (v : Shown Γ A I) (w : Shown Γ A J) :
    Shown Γ A (fun i => I i \ J i) := by
  have n := Shown.size v
  apply Listed.Spread.encode n
  apply Word.congr (SetWord.diff n (Shown.slots v) (Shown.slots w))
  intro i
  have e : (A i).image (I i \ J i) = (A i).image (I i) \ (A i).image (J i) := by
    ext
    simp only [Finset.mem_sdiff,Board.member]
  dsimp only
  rw [e]

theorem half (v : Shown Γ A I) (large : ∀ i, 2 ≤ (I i).card) :
    Shown Γ A (fun i => (A i).d.first (I i) ((I i).card / 2)) := by
  have n := Shown.size v
  apply Listed.Spread.encode n
  have ok : ∀ i, 2 ≤ ((A i).image (I i)).card := fun i => by
    rw [Board.image,Finset.card_map]; exact large i
  apply Word.congr (SetWord.half n (Shown.slots v) ok)
  intro i
  dsimp only
  rw [initial]
  change roster ((GI.Tables.Label.order _).first ((A i).image (I i))
    (((A i).image (I i)).card / 2)) = _
  rw [Board.image,Finset.card_map]

theorem single (v : Shown Γ A I) (one : ∀ i, (I i).card = 1) :
    Num Γ (fun i => ((A i).rank (Domain.single (I i) (one i))).val) := by
  let t := fun i => (A i).rank (Domain.single (I i) (one i))
  have e (i) : (A i).image (I i) = {t i} :=
    (congrArg (A i).image (Domain.single_eq _ (one i))).trans (Finset.map_singleton _ _)
  apply firstFin (p := fun i j => j ∈ (A i).image (I i)) (Shown.size v)
    (Shown.bits v) t (fun i => by rw [e]; exact Finset.mem_singleton_self _)
  intro i j lt hj
  rw [e,Finset.mem_singleton] at hj
  exact (ne_of_lt lt) (congrArg Fin.val hj)

end Mask

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
