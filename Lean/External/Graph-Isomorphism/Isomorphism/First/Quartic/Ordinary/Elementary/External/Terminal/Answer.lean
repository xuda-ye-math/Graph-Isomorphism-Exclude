module

public import Isomorphism.SingleExponential.Ordinary.Principal
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Point
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Finish
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Split

@[expose] public section

/-!
# Finishing a full table answer in the displayed numbering
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.RAM.First.Quartic.Inflation.Affine.Terminal

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate


variable {α : Type} {Γ : Context α} {d : α → ℕ} {z : ∀ i, Point (d i)}

variable (w : ShownAt Γ z) (a : ∀ i, (z i).M.Raw)
    (good : ∀ i, (z i).grid.Good (Fintype.card (z i).P) (a i))
    (hg : ∀ i, GammaHat (d i) (z i).M.G)
    (answer : Word Γ (fun i => Solvable.reply ((z i).M.available (hg i)).action (a i)))

include w good answer

theorem ShownAt.finish : Word Γ (fun i => Solvable.reply (z i).u
    (GI.Vector.Affine.Frame.Coordinate.finish (z i).C.simple (z i).y (a i))) := by
  have hw : Word Γ (fun i => Solvable.reply (z i).u (a i)) :=
    answer.congr (fun i => Seed.reply_eq (z i).view (hg i) (a i))
  refine Scalar.finish w.data (fun i => (z i).view) (fun i => (z i).C.simple)
    (fun i => (z i).y) w.left w.right a hw ?_ (fun i => (good i).2)
  intro i
  exact ((good i).1.trans ((z i).engine.solutions (z i).y)).le.trans
    ((z i).engine.chart.projective (z i).y)

end GI.RAM.First.Quartic.Inflation.Affine.Terminal
