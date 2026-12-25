module

public import Isomorphism.LogSquared.MatchRAM.Readout
public import Isomorphism.LogSquared.CoordinateRAM.ReadRaw
public import Isomorphism.LogSquared.ModelRAM.ScalarLoop

@[expose] public section

/-! # Transfer a displayed matrix group to the perfect-cover reader -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay

variable {B : α → Format} {n : α → ℕ} {D : α → Presentation}
    {R : ∀ i, RepresentationOf (B i) (n i) (D i)}
    (v : CoordinateTable Γ B n D R)

include v

theorem modelList :
    CoverPlay.Listed Γ (fun i => (D i).act) (fun i => (D i).rows) :=
  ⟨fun i => (D i).faithful,v.rows.count,v.rows.count.congr fun i => (D i).table.length,
    v.permutations,fun i => (D i).table.all⟩

theorem modelPull {β : Type} {Δ : Formula.Context β} {l : β → α} (w : Inclusion Γ Δ l) :
    CoordinateTable Δ (fun i => B (l i)) (fun i => n (l i))
      (fun i => D (l i)) (fun i => R (l i)) :=
  ⟨⟨v.space.field.weaken w,v.space.dim.weaken w,v.space.count.weaken w⟩,
    v.rows.pull l w.port w.value⟩

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
