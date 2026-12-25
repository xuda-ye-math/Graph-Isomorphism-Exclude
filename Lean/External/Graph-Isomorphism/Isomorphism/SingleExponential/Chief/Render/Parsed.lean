module

public import Isomorphism.SingleExponential.Chief.Render.Cell
public import Isomorphism.SingleExponential.Chief.Scale
public import Isomorphism.SingleExponential.Chief.Letters
public import Isomorphism.First.Enumeration.Mixed.Atoms.Signal
public import Isomorphism.First.Enumeration.Mixed.Roster.Filter

@[expose] public section

/-!
# An active row and its four letter subsets
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra GI.Primitive
open GI.Faithful.Ordinary.Elementary.Completion.Ticket
open Mixed.EvaluationRAM GI.RAM.ShortRead

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

open Mixed.EvaluationRAM.Header Mixed LabelScheme

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {d : α → ℕ} {z : ∀ i, Point (d i)} [∀ i, Nontrivial (z i).M.V]
    {r : ∀ i, (z i).Row}

abbrev Active (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i))
    (a : ∀ i, (z i).C.activeSlots) :=
  Spectral.At Γ (fun i => (z i).C.activeRows) a

structure Parsed (Γ : Context α) {d : α → ℕ} (z : ∀ i, Point (d i)) [∀ i, Nontrivial (z i).M.V]
    (r : ∀ i, (z i).Row) : Prop where
  shown : Shown Γ z
  row : Num Γ (fun i => (r i).val)
  large : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ j, (z (e j)).C.activeSlots, Active Δ (fun j => z (e j)) a →
    Num Δ (fun j => bit (((z (e j)).atom (r (e j))).large (a j)))
  table : ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ j, (z (e j)).C.activeSlots, Active Δ (fun j => z (e j)) a →
    ∀ h : ∀ j, (z (e j)).C.needsLetters (a j),
      Mixed.Atoms.Table Δ (fun j => ((z (e j)).atom (r (e j))).sets (a j) (h j))

namespace Parsed

variable (h : Parsed Γ z r)
include h

theorem weaken (inc : Inclusion Γ Δ e) : Parsed Δ (fun i => z (e i)) (fun i => r (e i)) where
  shown := h.shown.pull e inc.port inc.value
  row := h.row.weaken inc
  large j := h.large (chain inc j)
  table j := h.table (chain inc j)

theorem liftFin (n : α → ℕ) :
    Parsed (Γ.bindFin n) (fun i => z i.1) (fun i => r i.1) :=
  h.weaken (under Γ n)

theorem reindex (e : β → α) :
    Parsed (Γ.reindex e) (fun i => z (e i)) (fun i => r (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem letters (a : ∀ i, (z i).C.activeSlots) (ha : Active Γ z a) :
    Num Γ (fun i => bit ((z i).C.needsLetters (a i))) :=
  h.shown.layers.hasLetters a ha h.shown.degree

theorem natural (a : ∀ i, (z i).C.activeSlots) (ha : Active Γ z a)
    (hl : ∀ i, (z i).C.needsLetters (a i)) (g : ∀ i, (z i).C.slotFix (a i))
    (hg : Scan.Table Γ (fun i => (z i).u (g i).val)) :
    Scan.Table Γ (fun i => (z i).C.letterPerm (a i) (z i).main (hl i) (g i)) :=
  h.shown.layers.factorPerm a ha h.shown.degree (fun i => (z i).main) hl g hg

end Parsed

theorem Shown.parsed (w : Shown Γ z)
    (r : ∀ i, (z i).Row) (hr : Num Γ (fun i => (r i).val)) : Parsed Γ z r := by
  refine ⟨w,hr,?_,?_⟩
  · intro β Δ e inc a ha
    have h := w.pull e inc.port inc.value
    exact h.layers.activeLargeAt h.degree h.scale
      (fun i => (z (e i)).main) (fun i => r (e i)) (hr.weaken inc) a ha
  intro β Δ e inc a ha hl
  have h := w.pull e inc.port inc.value
  have n := h.layers.factorLetters a ha h.degree (fun i => (z (e i)).main) hl
  refine ⟨n,?_⟩
  intro j
  let m := fun i => (z (e i)).C.letterCount (a i) (z (e i)).main (hl i)
  apply SetWord.make n
  exact (h.layers.liftFin m).retainedAt (h.degree.liftFin m)
    (h.scale.liftFin m) (fun i => (z (e i.1)).main) (fun i => r (e i.1))
    ((hr.weaken inc).liftFin m) (fun i => a i.1) (ha.liftFin m) (fun i => hl i.1)
    (fun _ => j) (Num.const _ j.val) Sigma.snd (Num.finIndex _ _)


end GI.RAM.First.Quartic.Inflation.Affine.Terminal.SingleExponential
