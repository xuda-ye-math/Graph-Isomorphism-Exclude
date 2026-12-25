module

public import Isomorphism.LogSquared.LightRAM.Letters

@[expose] public section

/-! # Send the same spans to each pure subgroup with its own right shift -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

structure ReadyTask (aux : Solver) (Γ : Context α) (t : α → Task) : Prop where
  visible : Visible aux Γ (fun i => (t i).x)
  source : Word Γ (fun i => (t i).x.rows (t i).rs)
  target : Word Γ (fun i => (t i).x.rows (t i).ts)
  tail : Scan.Table Γ (fun i => (t i).x.amb (t i).z)
  size : Num Γ (fun i => (t i).x.width)
  generators : PermList Γ (fun i => (t i).gens.map (t i).u)

theorem ReadyTask.transported {t : α → Task} (h : ReadyTask aux Γ t) :
    Word Γ (fun i => (t i).x.rows ((t i).ts.map (t i).back)) :=
  h.visible.transported _ h.tail _ h.target

namespace Display

variable {s : α → Slice} (h : Display aux Γ s)
include h

set_option maxHeartbeats 750000 in
theorem requests : ReadyTask aux (Γ.bindFin fun i => (s i).reps.length)
    (fun z => (s z.1).request ((s z.1).reps.get z.2)) := by
  let l := fun i => (s i).reps
  let m := fun i => (l i).length
  have w := Atom.Probe.entries (l := l) (f := fun i => (s i).b.f) h.reps h.visible.total
  refine ⟨h.visible.liftFin m,h.source.liftFin m,
    h.target.liftFin m,?_,h.visible.total.liftFin m,Word.liftFin h.pure m⟩
  have z := w.mul (h.tail.liftFin m) (h.visible.total.liftFin m)
  refine Word.congr z ?_
  intro z
  change _ = (Codec.permutation _).put ((s z.1).b.x.amb
    (((l z.1).get z.2).val * (s z.1).z))
  rw [map_mul]
  rfl

end Display

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
