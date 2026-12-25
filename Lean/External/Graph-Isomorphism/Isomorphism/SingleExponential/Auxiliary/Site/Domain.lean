module

public import Isomorphism.SingleExponential.Auxiliary.Site.Image

@[expose] public section

/-!
# Reading and applying a union of factor domains

A chosen set of factor indices determines a mask on the original
letters. Each generator is kept on this mask and extended by the
identity elsewhere. The inverse coordinate conversion uses the
filtered order of the same letter list.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double.Site

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra Module MulOpposite
open GI.Auxiliary.SingleExponential.Recursion GI.Auxiliary.SingleExponential.Model
open GI.Position.Batches GI.Auxiliary.Projection BasisRAM
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open First.Quartic.Inflation Affine.Mixed First.Quartic.LabelScheme
open Adaptive TreeWire

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {w : α → Site}
    {k : α → ℕ} {d : ∀ i, Forest.Display (w i).x (Fin (k i))}
    {r : ∀ i, Finset (Fin (k i))}

abbrev Shown (Γ : Formula.Context α) (d : ∀ i, Forest.Display (w i).x (Fin (k i)))
    (r : ∀ i, Finset (Fin (k i))) :=
  Cover.Shown Γ (fun i => board (w i).j.charged) (fun i => (d i).domain (r i))

theorem show_union (h : Visible Γ w) (a : DomainWire.Listed Γ d) (hr : SetWord Γ r) :
    Shown Γ d r := by
  let n := fun i => (w i).j.degree
  let m := fun z : Σ i, Fin (n i) => k z.1
  let f := fun i => board (w i).j.charged
  have u := ((hr.liftFin n).liftFin m).mem Sigma.snd (Num.finIndex (Γ.bindFin n) m)
  have v := DomainWire.Listed.entries (d := fun z : Σ i, Fin (n i) => d z.1)
    (Archive.Visible.liftFin a n)
  have b := Cover.Shown.atSlot v (fun z => z.1.2) ((Num.finIndex Γ n).liftFin m)
  apply Cover.Shown.make h.display.degree
  apply (bit_exists (Γ := Γ.bindFin n) (n := m) (q := fun z j => j ∈ r z.1 ∧ (f z.1).slot z.2 ∈ (d z.1).D.block j)
    ((DomainWire.Listed.count a).liftFin n) (bit_and u b)).congr
  intro z
  exact congrArg bit (propext Finset.mem_biUnion.symm)

namespace Shown

variable (v : Shown Γ d r)
include v

theorem weaken {e : β → α} (f : Inclusion Γ Δ e) :
    Shown Δ (fun i => d (e i)) (fun i => r (e i)) := Word.weaken v f

theorem reindex (e : β → α) : Shown (Γ.reindex e) (fun i => d (e i)) (fun i => r (e i)) :=
  Word.reindex v e

theorem liftFin (n : α → ℕ) :
    Shown (Γ.bindFin n) (fun z => d z.1) (fun z => r z.1) := Word.liftFin v n

theorem degree : Num Γ (fun i => ((d i).domain (r i)).card) := Cover.Shown.card v

theorem mask (g : ∀ i, (w i).x.K) (hg : Scan.Table Γ (fun i => (w i).u (g i))) :
    Scan.Table Γ (fun i => (w i).u ((d i).parts.mask (r i) (g i)).val) :=
  DomainWire.mask (fun i => (w i).j.charged) _ v
    (fun i => (w i).j.charged.π (g i).val) hg
    (fun i => (w i).j.charged.π ((d i).parts.mask (r i) (g i)).val.val)
    (fun i => (d i).on_mask (r i) (g i)) (fun i => (d i).off_domain (r i) _)

theorem restrict (g : ∀ i, (d i).parts.block (r i))
    (hg : Scan.Table Γ (fun i => (w i).u (g i).val)) :
    Scan.Table Γ (fun i => (d i).action (r i) (g i)) :=
  DomainWire.restrict (fun i => (w i).j.charged) _ v
    (fun i => (w i).j.charged.π (g i).val.val) hg _
    (fun i => (d i).acts (r i) (g i))

end Shown

end GI.RAM.Auxiliary.SingleExponential.Double.Site
