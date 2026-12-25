module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreMarks
public import GIReduce.LogSquared.Positions.ListedDual
public import GIMachine.First.Quartic.LabelScheme.Roster

@[expose] public section

/-! # Filter an ordered alphabet against a displayed list of constraints -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.RAM.ShortRead GI.RAM.First.Quartic.LabelScheme
variable {X Y : α → Type} {f : ∀ i, X i → Bits} {g : ∀ i, Y i → Bits}
    {l : ∀ i, List (X i)} {s : ∀ i, List (Y i)}

theorem against (hl : Archive.Visible Γ f l) (hs : Archive.Visible Γ g s)
    (p : ∀ i, X i → Bool) (q : ∀ i, X i → Y i → Prop)
    (ok : ∀ i x, p i x = true ↔ ∀ y ∈ s i, q i x y)
    (test : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
      ∀ (x : ∀ i, X (e i)) (y : ∀ i, Y (e i)), Word Δ (fun i => f (e i) (x i)) →
        Word Δ (fun i => g (e i) (y i)) → Num Δ (fun i => bit (q (e i) (x i) (y i)))) :
    Archive.Visible Γ f (fun i => (l i).filter (p i)) := by
  let m := fun i => (l i).length
  let n := fun z : Σ i, Fin (m i) => (s z.1).length
  let x := fun z : Σ i, Fin (m i) => (l z.1).get z.2
  let Δ := (Γ.bindFin m).bindFin n
  have inc : Inclusion Γ Δ (fun z => z.1.1) := ⟨some ∘ some,fun _ _ => rfl⟩
  have h := test inc (fun z => x z.1) (fun z => (s z.1.1).get z.2)
    (hl.entries.liftFin n) (hs.liftFin m).entries
  apply hl.filter
  apply (bit_forall (q := fun z j => q z.1 (x z) ((s z.1).get j)) (hs.liftFin m).count h).congr
  exact fun z => congrArg bit (propext (List.forall_mem_iff_get.symm.trans (ok z.1 (x z)).symm))

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
