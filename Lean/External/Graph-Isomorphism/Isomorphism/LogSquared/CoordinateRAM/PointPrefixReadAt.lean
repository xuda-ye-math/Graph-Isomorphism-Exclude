module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixTests

@[expose] public section

/-! # Discharge representative coverage and perform the original ordered cache scan -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

variable {β : Type} {Δ : Formula.Context β} {e : β → α} {a : α → Deck}

abbrev Loaded (Γ : Formula.Context α) (a : α → Deck) (c : ∀ i, (a i).cache) :=
  Table (fun i => (a i).D) (fun i => (a i).N) Γ (fun i => (a i).U) c

theorem Loaded.pull {c : ∀ i, (a i).cache} (v : Loaded Γ a c) (j : Inclusion Γ Δ e) :
    Loaded Δ (a ∘ e) (fun i => c (e i)) :=
  Archive.Visible.pull v e j.port j.value

def extendBy (Γ : Formula.Context α) (m : α → ℕ) :
    Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩

theorem Input.readAt (h : Input Γ a) {c : ∀ i, (a i).cache} (v : Loaded Γ a c)
    (x : ∀ i, (a i).A.Frame) (hx : FrameWord Γ a x) (fit : Fit a x)
    (w : ∀ i, (a i).G) (hw : MoveWord Γ a w) :
    Word Γ (fun i => Solvable.reply (a i).U (Prefix.readAt (a i).A (a i).D (c i) (x i) (w i))) := by
  have find := fun i => (h.sound i).covers (x i) (fit i) (w i)
  apply Table.seek _ _ v x (fun i => ((h.sound i).frames _).mpr (fit i)) fit
    (fun i y => (a i).D.member (x i) (y⁻¹ * w i)) find
  let m := fun i => (a i).tape.length
  let t := fun z : Σ i, Fin (m i) => (a z.1).tape.get z.2
  have t' := h.pull (extendBy Γ m)
  exact bit_and (t'.same (x := fun z => (t z).1) (y := fun z => x z.1)
    h.frameList.entries (Word.liftFin hx m))
    (t'.difference (x := fun z => x z.1) (Word.liftFin hx m) (fun z => fit z.1)
      (v := fun z => (t z).2) (w := fun z => w z.1) h.moveList.entries (Word.liftFin hw m))

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
