module

public import Isomorphism.LogSquared.LocalRAM.ReadSource
public import Isomorphism.First.Quartic.Ordinary.RowLayer.Result

@[expose] public section

/-!
# Kernel orbits and the descended action without enumerating the marks

The full and shortened presentations retain the same position set.
A lifted top element therefore induces the same numbered row
permutation in either presentation.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

namespace Visible

variable (v : Visible Γ x)
include v

theorem weaken {β : Type} {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (fun i => x (e i)) := by
  have h := v.screen.data
  exact ⟨⟨⟨h.degree.weaken inc,h.measure.weaken inc,h.frame.weaken inc⟩,
    v.screen.top.pull e inc.port inc.value,fun i => v.screen.valid (e i)⟩,v.pair.weaken inc⟩

theorem orbits (b : Bool) : Orbits.Known Γ (fun i => ((x i).original b).system) :=
  (v.source b).system v.screen.top (fun i => (v.screen.valid i).2) heightOperations

theorem rows (b : Bool) : Num Γ (fun i => (((x i).original b).source.layer b).count) :=
  (v.orbits b).classes

theorem row (b : Bool) (q : ∀ i, ((x i).original b).source.Q)
    (hq : Scan.Table Γ (fun i => ((x i).original b).source.Q.subtype (q i))) :
    Scan.Table Γ (fun i => (((x i).original b).source.projection b).rows (q i)) := by
  have hp := (v.source b).pick v.screen.top q hq
  have hk := RowMarks.positions v.screen.data (fun i => (v.screen.valid i).2) heightOperations
    (fun i => (((x i).original b).source.pick (q i)).val) hp b
  exact (v.orbits b).descend
    (fun i => (x i).u.F.numberedPositions b (((x i).original b).source.pick (q i)).val)
    (fun i => (((x i).original b).source.projection b).rows (q i)) hk
    (fun i => parent_equiv ((x i).original b).source b (q i))

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
