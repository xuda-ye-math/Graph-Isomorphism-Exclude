module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Transfer
public import GIMachine.First.Atom.Pointwise.Columns

@[expose] public section

/-!
# Keeping the suffix of the numbered action

In each direction we read the old suffix before writing the new
one. Only its offset changes. The first block is transported by
the inclusion of the retained positions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.QuarticProjection.Listed

open GI.RAM.ShortRead GI.RAM.QuarticProjection GI.FiniteAlgebra.Transport

namespace Slots

variable {α β : Type} {Γ : Formula.Context α} {n k b : α → ℕ}
    {f : ∀ i, Fin (k i) ↪ Fin (n i)}
    {p : ∀ i, Perm (n i)} {q : ∀ i, Perm (k i)}
    {s : ∀ i, Perm (b i)}

theorem suffix (hn : Num Γ n) (hb : Num Γ b)
    (hw : Scan.Table Γ (fun i => Lift.block (n i) (b i) (p i,s i))) :
    Scan.Table Γ s := by
  apply Scan.table hb
  have hi := (hn.liftFin b).add (Num.finIndex Γ b)
  apply (((hw.liftFin b).apply (j := fun z => Fin.natAdd (n z.1) z.2) hi).sub
    (hn.liftFin b)).congr
  intro z
  rw [Lift.right,Fin.val_natAdd,Nat.add_sub_cancel_left]

variable (h : Slots Γ f)
include h

theorem down (hb : Num Γ b)
    (hw : Scan.Table Γ (fun i => Lift.block (n i) (b i) (p i,s i)))
    (he : ∀ i j, p i (f i j) = f i (q i j)) :
    Scan.Table Γ (fun i => Lift.block (k i) (b i) (q i,s i)) :=
  block_table h.count hb (h.restrict
    (Atom.Pointwise.left_table (p := p) h.degree hw (fun _ => Lift.left _)) he)
    (suffix h.degree hb hw)

theorem up (hb : Num Γ b)
    (hw : Scan.Table Γ (fun i => Lift.block (k i) (b i) (q i,s i)))
    (he : ∀ i j, p i (f i j) = f i (q i j))
    (fix : ∀ i x, (∀ j, f i j ≠ x) → p i x = x) :
    Scan.Table Γ (fun i => Lift.block (n i) (b i) (p i,s i)) :=
  block_table h.degree hb (h.extend
    (Atom.Pointwise.left_table (p := q) h.count hw (fun _ => Lift.left _)) he fix)
    (suffix h.count hb hw)

end Slots
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EqualizerRAM

