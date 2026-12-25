module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixAccess

@[expose] public section

/-! # Enumerate the unmarked slots in roster order and keep their two projections -/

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

namespace Deck

theorem slots_eq (z : Deck) (h : z.Sound) :
    z.tape = z.D.frames.flatMap fun x => (z.D.reps x none).map fun w => (x,w) := by
  unfold tape slots Prefix.keys
  simp only [Nat.add_zero]
  rw [List.filter_eq_self.mpr (fun x hx => decide_eq_true ((h.frames x).mp hx))]

end Deck

namespace Input
variable (h : Input Γ a)
include h

theorem slotsVisible (f : ∀ i, ((a i).A.Frame × (a i).G) → Bits)
    (showPair : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ x, FrameWord Δ (a ∘ e) x → ∀ w, MoveWord Δ (a ∘ e) w →
        Word Δ (fun i => f (e i) (x i,w i))) :
    Archive.Visible Γ f (fun i => (a i).tape) := by
  let l := fun i => (a i).D.frames
  let m := fun i => (l i).length
  let x := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  let t := fun z : Σ i, Fin (m i) => (a z.1).D.reps (x z) none
  let n := fun z => (t z).length
  have j : Inclusion Γ (Γ.bindFin m) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have r := (h.access j).reps x h.frames.entries
    (fun z => ((h.sound z.1).frames _).mp (List.get_mem _ _)) (fun _ => none)
    (Word.const _ [])
  have k : Inclusion Γ ((Γ.bindFin m).bindFin n) (fun z => z.1.1) :=
    ⟨some ∘ some,fun _ _ => rfl⟩
  have w := showPair k (fun z => x z.1) (h.frames.entries.liftFin n)
    (fun z => (t z.1).get z.2) r.entries
  apply Archive.Visible.congr _ (fun i => (Deck.slots_eq _ (h.sound i)).symm)
  apply Archive.flatMap l (fun i y => ((a i).D.reps y none).map fun g => (y,g)) h.frames.count
  exact Archive.map t (fun z g => (x z,g)) r.count w

theorem frameList :
    Archive.Visible Γ (fun i p => (a i).frame p.1) (fun i => (a i).tape) :=
  h.slotsVisible _ (fun _ _ hx _ _ => hx)

theorem moveList :
    Archive.Visible Γ (fun i p => (a i).image p.2) (fun i => (a i).tape) :=
  h.slotsVisible _ (fun _ _ _ _ hw => hw)

end Input

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
