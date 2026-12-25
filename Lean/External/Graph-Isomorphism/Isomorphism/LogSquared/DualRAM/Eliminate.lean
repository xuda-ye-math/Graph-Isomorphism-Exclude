module

public import Isomorphism.LogSquared.DualRAM.Rows
public import Isomorphism.LogSquared.DualRAM.Tables

@[expose] public section

/-! # Solving the common fixed-space equations without group enumeration -/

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

open Cut

namespace Given

variable {α : Type} {Γ : Context α} {z : α → SlotInput}
    (h : Given Γ z) (s : ∀ i, Fin ((z i).j + 1))
    (hs : Num Γ (fun i => (s i).val))
include h hs

theorem commutator (k : ∀ i, Fin (total (s i))) (hk : Num Γ (fun i => (k i).val)) :
    Word Γ (fun i => (z i).board.encode ((z i).matrix (s i) (k i))) := by
  let a := fun i => σ (s i) (three (test (s i) (k i)).1)
  let b := fun i => σ (s i) (three (test (s i) (k i)).2)
  have m := Cut.count (s := s) h.letters hs
  have first := h.image a (triple_table (s := s) h.letters hs (fun i => (k i).divNat)
    (Atom.Prime.divide hk m))
  have second := h.image b (triple_table (s := s) h.letters hs (fun i => (k i).modNat)
    (Radix.mod hk m))
  apply Word.congr (h.display.commutator (fun i => (z i).image (a i))
    (fun i => (z i).image (b i)) first second)
  intro i
  exact congrArg (z i).board.encode ((z i).pair (a i) (b i)).symm

theorem checks :
    Elimination.Actions Γ (fun i => (z i).action) (fun i => (z i).c)
      (fun i => (z i).checks (s i)) := by
  have m := Cut.count (s := s) h.letters hs
  refine ⟨h.display.prime,h.display.width,h.display.basis,
    (m.mul m).congr (fun i => ((z i).length (s i)).symm),?_⟩
  let n := fun i => ((z i).checks (s i)).length
  let k := fun u : (i : α) × Fin (n i) => Fin.cast ((z u.1).length (s u.1)) u.2
  have mat := (h.lift n).commutator (fun u => s u.1) (hs.liftFin n) k (Num.finIndex Γ n)
  apply Word.congr ((h.display.lift n).rowsOf
    (fun u => (z u.1).matrix (s u.1) (k u)) mat)
  intro u
  rw [(z u.1).act_at]
  rfl

theorem eliminated :
    Word Γ (fun i => Elimination.rows (z i).c.tests ((z i).rows (s i))) :=
  (h.checks s hs).fixed (fun _ => []) (Word.bit Γ false)

end Given

end GI.LogSquared.ShortDual
end
