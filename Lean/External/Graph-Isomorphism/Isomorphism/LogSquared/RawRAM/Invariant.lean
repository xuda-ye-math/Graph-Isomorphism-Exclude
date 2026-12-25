module

public import Isomorphism.LogSquared.RawRAM.Schedule

@[expose] public section

/-! # Validity of the intermediate pairs and the accumulator bound -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Feedback.RawPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Site)
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary GI.RAM.First.Labels
open GI.LogSquared.Affine.Raw (Item Replies)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.Large.Linear GI.Faithful.Layer
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine (Section Cursor)
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

open GI.LogSquared.Affine.Raw (pairs)
namespace SeriesRun

namespace Run

variable {E : Rule} {r : Run} {extra : Bits}

structure Valid (r : Run) (extra : Bits) (E : Rule) : Prop where
  initial : r.x.sample.t.Valid r.x.F.leftover r.z
  short : r.x.sample.t.ShortList r.z
  leaves : ∀ q ∈ r.root.requests r.f, Accepts E extra r.x q (r.f q) (r.s q)

theorem used (r : Run) (i : ℕ) : List.IsPrefix (r.trace i) (r.root.requests r.f) :=
  initial_segment (Cursor.root r.x) r.z r.f _

variable (h : r.Valid extra E)
include h

theorem accepted (i : ℕ) (hi : i < r.count) :
    ∀ q ∈ r.issued i, Accepts E extra r.x q (r.f q) (r.s q) := by
  intro q hq
  apply h.leaves q
  apply (r.used (i+1)).subset
  rw [(r.step i hi).1]
  exact List.mem_append_right _ hq

theorem previous (i : ℕ) (hi : i < r.count) :
    r.x.sample.t.Valid (r.level (i+1)).next.B (r.state i) := by
  rw [r.next_level i hi]
  exact GI.LogSquared.Affine.Raw.valid r.x.F.leftover_inside r.z
    (r.level i).above (r.level i).series r.f h.initial
    (fun q hq => (h.leaves q ((r.used i).subset hq)).1)

theorem bound (i : ℕ) : (r.word i).length ≤ r.x.sample.pairLimit :=
  r.x.sample.pair_limit _ (GI.LogSquared.Affine.Raw.short r.x.F.leftover_inside
    r.z (r.level i).above (r.level i).series r.f h.short)

end Run

end SeriesRun

end GI.LogSquared.Feedback.RawPlay
end
