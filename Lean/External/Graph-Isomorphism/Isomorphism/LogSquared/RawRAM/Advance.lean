module

public import Isomorphism.LogSquared.RawRAM.Invariant
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Fold

@[expose] public section

/-! # Computing each reverse step from its index and pair accumulator -/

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

include src in
theorem length : Num Γ (fun i => (r i).count) := First.Cap.fixed_power src.engine.n 2

include impl src lower upper ok

theorem update : Fold.Turn Γ (fun i => (r i).count) (fun i => (r i).script)
    (fun i => (r i).word) := by
  intro β Δ e inc j hj hy
  let q := fun i => (r (e i)).level ((j i).val+1)
  let y := fun i => (r (e i)).state (j i).val
  have t := src.weaken inc
  have index := ((length r src).weaken inc).sub (hj.add (Num.const Δ 1))
  have found := Cursor.atIndex (fun i => Cursor.root (r (e i)).x)
    t.engine (lower.weaken inc) (upper.weaken inc) (fun _ => Cursor.built _) index
  have h := turn impl q y (fun i => (r (e i)).f) (fun i => (r (e i)).s)
    t found (upper.weaken inc) (fun _ => (Cursor.built _).seek _) hy
    (fun i => Run.previous (ok (e i)) _ (j i).isLt)
    (fun i => Run.accepted (ok (e i)) _ (j i).isLt)
  exact h.congr (fun _ => rfl) (fun i => congrArg (r (e i)).x.sample.pairs
    ((r (e i)).step _ (j i).isLt).2.symm)

end SeriesRun

end GI.LogSquared.Feedback.RawPlay
end
