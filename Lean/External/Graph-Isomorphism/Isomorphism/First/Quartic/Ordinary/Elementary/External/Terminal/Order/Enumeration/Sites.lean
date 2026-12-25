module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Addresses
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Cell

@[expose] public section

/-!
# Reading a position as an active slot with an optional letter
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

attribute [local irreducible] Frame.Chief.letterCount

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

abbrev Sites (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i))
    [∀ i, Nontrivial (z i).M.V] (r : ∀ i, (z i).Row) :=
  Spectral.At Γ (fun i => ((z i).atom (r i)).positions)

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem site (a : ∀ i, ((z i).atom (r i)).Address)
    (ha : Active Γ z (fun i => ((z i).atom (r i)).original (a i)))
    (hb : Num Γ (fun i => ((z i).atom (r i)).offset (a i))) :
    Sites Γ z r a :=
  h.addresses.find (fun i => ((z i).atom (r i)).address_injective)
    (fun i => ((z i).atom (r i)).positions_nodup)
    (ha.key.add (h.shown.layers.activeLength.mul hb))
    (fun i => ((z i).atom (r i)).positions_full _)

theorem slotOf {a : ∀ i, ((z i).atom (r i)).Address} (ha : Sites Γ z r a) :
    Active Γ z (fun i => ((z i).atom (r i)).original (a i)) := by
  have x := h.addresses.get ha
  have n := h.shown.layers.activeLength
  apply Active.make
  apply (x.sub (n.mul (Atom.Prime.divide x n))).congr
  exact fun i => (Nat.mod_def _ _).symm.trans (((z i).atom (r i)).address_rank _)

theorem offsetOf {a : ∀ i, ((z i).atom (r i)).Address} (ha : Sites Γ z r a) :
    Num Γ (fun i => ((z i).atom (r i)).offset (a i)) :=
  (Atom.Prime.divide (h.addresses.get ha) h.shown.layers.activeLength).congr
    fun i => ((z i).atom (r i)).address_offset _

theorem siteSmall (a : ∀ i, ((z i).atom (r i)).Small)
    (ha : Active Γ z (fun i => (a i).val)) :
    Sites Γ z r (fun i => Sum.inl (a i)) :=
  h.site (fun i => Sum.inl (a i)) ha (Num.const _ 0)

variable (g : ∀ i, ((z i).atom (r i)).group)
    (j : ∀ i, ((z i).atom (r i)).Big)

theorem siteLetter (hj : Active Γ z (fun i => (j i).val))
    (t : ∀ i, RetainedLetters (((z i).atom (r i)).labels (j i)))
    (ht : Num Γ (fun i => (t i).2.val.val)) :
    Site Γ (fun i => (z i).evalCell (r i) (g i))
      (fun i => ((z i).atom (r i)).letter (j i) (t i)) :=
  h.site (fun i => ((z i).atom (r i)).letter (j i) (t i)) hj (ht.add (Num.const _ 1))

theorem letterAt (t : ∀ i, RetainedLetters (((z i).atom (r i)).labels (j i)))
    (hs : Site Γ (fun i => (z i).evalCell (r i) (g i))
      (fun i => ((z i).atom (r i)).letter (j i) (t i))) :
    Num Γ (fun i => (t i).2.val.val) := by
  have k := h.offsetOf (a := fun i => ((z i).atom (r i)).letter (j i) (t i)) hs
  exact (k.sub (Num.const _ 1)).congr fun _ => Nat.add_sub_cancel _ _

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
