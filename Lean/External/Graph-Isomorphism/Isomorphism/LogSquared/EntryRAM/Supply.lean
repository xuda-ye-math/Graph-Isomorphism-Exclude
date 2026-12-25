module

public import Isomorphism.LogSquared.EntryRAM.Root

@[expose] public section

/-! # Reading a visible table on a subframe -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.RelativeEntry

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame GI.Tasks
open GI.RAM.First.Quartic.Inflation GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear GI.Quartic.Large.Linear.Jobs.VectorRAM
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal GI.Vector.Homogeneous.Relative
open GI.LogSquared.Feedback GI.Tables GI.Tables.Fixed
open GI.LogSquared.Wide.Wire.Payload GI.LogSquared.Wide.Wire.RelativeRun
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : ℕ}
variable {main : GI.CFSG} {r : Rates}

variable {x : α → WideEnd.Scene e}

structure Supply (Γ : Context α) (x : α → WideEnd.Scene e) : Prop where
  shown : Host.Shown Γ (fun i => (x i).a)
  input : WideEnd.Input Γ x
  size : Num Γ (fun i => (x i).size)
  width : Num Γ (fun i => Wide.width (x i).d (x i).a.w)
  capacity : Num Γ (fun i => (x i).a.n)

namespace Supply
variable (g : Supply Γ x)
include g

theorem pull {f : β → α} (inc : Inclusion Γ Δ f) : Supply Δ (fun i => x (f i)) :=
  ⟨g.shown.pull inc,g.input.pull f inc.port inc.value,g.size.weaken inc,g.width.weaken inc,
    g.capacity.weaken inc⟩

theorem reindex (f : β → α) : Supply (Γ.reindex f) (fun i => x (f i)) :=
  g.pull ⟨id,fun _ _ => rfl⟩

variable (p : ∀ i, Door (x i) r) {M : ∀ i, Door.FrameOf (x i)}
    (j : ∀ i, Door.Sub (x i) (M i))

theorem head : Head Γ (fun i => (p i).atlas (j i)) :=
  ⟨g.input.core.data.degree,g.input.core.data.columns.gens,
    g.input.relations (fun i => (x i).leaf.ordered),g.input.lifts⟩

theorem table (run : CellRuns main r) (hm : ∀ i, (M i).Bounds (x i).size)
    (v : ∀ i, Tables.Input (M i).G)
    (hv : ∀ i, Visible ((x i).y.problem.denote.comp (j i).into) (v i))
    (hc : ∀ i, (v i).measure (presentation (M i)) ≤ (x i).a.n)
    (packet : Word Γ (fun i => ((v i).packet (TerminalEntry.scope (j i)).raw).encode)) :
    Plays Γ (fun i => (x i).a.port.log
      ((p i).tables main (j i) (hm i) (v i) (hv i) (hc i)).body)
      (fun i => Solvable.reply ((Jobs.cover (x i).N).comp (j i).into)
        (((p i).tables main (j i) (hm i) (v i) (hv i) (hc i)).body.run (x i).a.f)) := by
  let a := fun i => (p i).atlas (j i)
  let task := fun i => (p i).task (j i) (v i) (hv i) (hc i)
  have src := Source.of_raw (x := a) (t := fun i => v i) (g.head p j) packet
  have data : ContextData Γ a task :=
    ⟨src,⟨g.shown.measure,fun i => (x i).a.valid,fun _ _ => rfl⟩,g.shown.degree,
      g.shown.scale,g.width,g.capacity⟩
  apply (RelativeRun.solve run data).congr <;> intro i <;> rfl

end Supply

end GI.LogSquared.Wide.Wire.RelativeEntry
end
