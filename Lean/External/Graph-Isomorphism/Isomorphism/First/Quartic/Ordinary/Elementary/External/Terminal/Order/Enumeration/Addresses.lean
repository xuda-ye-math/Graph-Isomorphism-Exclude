module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Slots
public import Isomorphism.First.Enumeration.Mixed.Atoms.Key

@[expose] public section

/-!
# Computing all mixed position addresses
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

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem lettersAt (j : ∀ i, ((z i).atom (r i)).Big) (hj : Active Γ z (fun i => (j i).val)) :
    Coded Γ (fun i => ((z i).atom (r i)).address) (fun i =>
      ((((z i).atom (r i)).alphabet (j i)).filterMap
        (keepLetter (((z i).atom (r i)).labels (j i)))).map
          (((z i).atom (r i)).letter (j i))) := by
  let t := fun i => (z i).atom (r i)
  let v := fun i => (t i).compressed (j i)
  let n := fun i => (z i).C.letterCount (j i).val (z i).main (v i)
  let k := fun i (x : Fin (n i)) =>
    (z i).place (j i).val + (z i).C.activeRows.length * (x.val + 1)
  have b := h.table (here Γ) _ hj v
  have a := b.surviving k ((hj.key.liftFin n).add
    ((h.shown.layers.activeLength.liftFin n).mul ((Num.finIndex Γ n).add (Num.const _ 1))))
  apply Archive.Records.congr a
  intro i
  rw [List.map_map]
  rfl

theorem letterList :
    Coded Γ (fun i => ((z i).atom (r i)).address)
      (fun i => ((z i).atom (r i)).positionLetters.map Sum.inr) := by
  let t := fun i => (z i).atom (r i)
  let f := fun i (j : (t i).Big) => (((t i).alphabet j).filterMap
    (keepLetter ((t i).labels j))).map ((t i).letter j)
  let n := fun i => (t i).bigList.length
  have h' := (h.liftFin n).lettersAt (fun a => (t a.1).bigList.get a.2) h.allBig
  have c := Coded.flatMap (l := fun i => (t i).bigList) (j := fun i => (t i).address)
    f h.big.count h'
  apply Archive.Visible.congr c.visible
  intro i
  change (t i).bigList.flatMap (f i) = _
  rw [Frame.Chief.AtomRow.positionLetters,SlotSplit.positionLetters,List.map_flatMap]
  apply congrArg (List.flatMap · (t i).bigList)
  funext j
  rw [List.map_map]
  rfl

theorem smallList :
    Coded Γ (fun i => ((z i).atom (r i)).address)
      (fun i => ((z i).atom (r i)).smallList.map Sum.inl) := by
  apply Coded.map (fun i => Sum.inl) h.small.count
  apply h.small.entries.congr
  intro a
  simp only [Frame.Chief.AtomRow.address,Frame.Chief.AtomRow.original,Frame.Chief.AtomRow.offset,
    mul_zero,add_zero]

theorem addresses : Coded Γ (fun i => ((z i).atom (r i)).address)
    (fun i => ((z i).atom (r i)).positions) := by
  let : ∀ i, DecidableEq ((z i).atom (r i)).Address :=
    fun i => ((z i).atom (r i)).display.decX
  exact (h.smallList.append h.letterList).dedup (fun i => ((z i).atom (r i)).address_injective)

end Parsed

end GI.RAM.First.Quartic.Inflation.Affine.Terminal

