module

public import Isomorphism.LogSquared.DualRAM.Letters
public import Isomorphism.LogSquared.DualRAM.Given
public import GIMachine.First.Direct.Mask.Search
public import GIMachine.Quartic.Affine.Labels.Radix

@[expose] public section

/-! # Writing a full permutation table using the three decoded letters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.ShortDual

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.RAM.Quartic.Aligned.Common
open GI.LogSquared.StraightLine
open GI.RAM.First.Quartic.Inflation.Solvable.Multiplicative (Data Inversion)
open scoped _root_.Classical commutatorElement

open GI.Vector.Coordinates.Alternating
open Module

open GI.Position.Batches.Mixed
open GI.RAM.First.Direct

namespace Cut

variable {α : Type} {Γ : Context α} {j : α → ℕ}
  {s : ∀ i, Fin (j i + 1)}

theorem table (n : Num Γ j) (a b c : ∀ i, Fin (j i))
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (hc : Num Γ (fun i => (c i).val)) :
    Scan.Table Γ (fun i => (Roster.cycle (a i) (b i) (c i)).val) := by
  have active := bit_and (bit_not (Mask.equal (x := a) (y := b) ha hb))
    (bit_and (bit_not (Mask.equal (x := a) (y := c) ha hc))
      (bit_not (Mask.equal (x := b) (y := c) hb hc)))
  have prod := (Mask.swap (x := a) (y := b) n ha hb).mul
    (Mask.swap (x := a) (y := c) n ha hc) n
  apply Word.congr (Word.iteEq active (Num.const _ 1) prod (Scan.Table.identity n))
  intro i
  dsimp only
  by_cases h : a i ≠ b i ∧ a i ≠ c i ∧ b i ≠ c i
  · rw [bit_true h,ite_eq_left rfl,Roster.cycle,dite_eq_left h]
  rw [bit_false h,ite_eq_right (by decide : (0:ℕ) ≠ 1),Roster.cycle,dite_eq_right h]
  rfl

theorem count (n : Num Γ j) (hs : Num Γ (fun i => (s i).val)) :
    Num Γ (fun i => size (s i)) :=
  (n.sub hs).mul ((n.sub hs).mul (n.sub hs))

theorem triple_table (n : Num Γ j) (hs : Num Γ (fun i => (s i).val))
    (k : ∀ i, Fin (size (s i))) (hk : Num Γ (fun i => (k i).val)) :
    Scan.Table Γ (fun i => (σ (s i) (three (triple (s i) (k i)))).val) := by
  let t := fun i => triple (s i) (k i)
  have w := n.sub hs
  have r := Radix.mod hk (w.mul w)
  have a : Num Γ (fun i => (t i).1.val.val) :=
    hs.add (Atom.Prime.divide hk (w.mul w))
  have b : Num Γ (fun i => (t i).2.1.val.val) := hs.add (Atom.Prime.divide r w)
  have c : Num Γ (fun i => (t i).2.2.val.val) := hs.add (Radix.mod r w)
  apply Word.congr (table n (fun i => (t i).1.val) (fun i => (t i).2.1.val)
    (fun i => (t i).2.2.val) a b c)
  intro i
  dsimp only
  rw [three,turn]

end Cut

end GI.LogSquared.ShortDual
end
