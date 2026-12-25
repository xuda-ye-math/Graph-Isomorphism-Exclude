module

public import Isomorphism.LogSquared.RawRAM.Advance

@[expose] public section

/-! # Full raw affine traversal from a uniform leaf implementation -/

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

variable {E : Rule} {extra : α → Bits} (impl : Effective E)
    (r : α → Run) (src : Base Γ (fun i => (r i).x) extra)
    (lower : Word Γ (fun i => ((r i).x.F.partSlice (some false)).generatorBits))
    (upper : Word Γ (fun i => (r i).x.F.leftover.generatorBits))
    (ok : ∀ i, (r i).Valid (extra i) E)

include impl src lower upper ok

theorem replay (input : Word Γ (fun i => (r i).x.sample.pairs (r i).z)) :
    Plays Γ (fun i => ((r i).root.requests (r i).f).flatMap (r i).s)
      (fun i => (r i).x.sample.pairs ((r i).root.run (r i).f)) := by
  have start : Word Γ (fun i => (r i).word 0) :=
    input.congr fun i => congrArg (r i).x.sample.pairs (r i).initial.2.symm
  have h := Plays.fold (N := fun i => (r i).count) (p := fun i => (r i).script)
    (u := fun i => (r i).word) start (length r src) (update impl r src lower upper ok)
    src.engine.pairLimit (fun i j _ => Run.bound (ok i) j)
  apply h.congr (fun i => (r i).complete)
  intro i
  rw [Run.word,Run.state,(r i).last]
  rfl

end SeriesRun

end GI.LogSquared.Feedback.RawPlay
end
