module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreRequest

@[expose] public section

/-! # Read a correction from its kernel, transversal and ordered linear replies -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)

abbrev perm (i : α) := act (x i).stabilizerAction (z i)

def Lists (Γ : Formula.Context α) : Prop :=
  PermList Γ (fun i => (kernelRows (x i) (r := r i) (z i)).map (perm z i)) ∧
  PermList Γ (fun i => (tails (x i) (h i) (main i) (z i)).map (perm z i))

abbrev Solvers := ∀ i, branch (z i) → Option (GeneratorCoset (selected (x i) (h i) (main i) (z i)).T)

def Results (Γ : Formula.Context α) (s : Solvers h main z) : Prop :=
  let l := fun i => tails (x i) (h i) (main i) (z i)
  Word (Γ.bindFin fun i => (l i).length) (fun w =>
    Solvable.reply ((perm z w.1).comp (selected (x w.1) (h w.1) (main w.1) (z w.1)).T.subtype)
      (s w.1 ((l w.1).get w.2)))

def output (s : Solvers h main z) (i : α) :=
  finish (branch (z i)).subtype (z i).rep
    (retain (points (x i) (z i)).ρ (points (x i) (z i)).points
      (restore (kernelRows (x i) (r := r i) (z i)) (selected (x i) (h i) (main i) (z i)).T
        (tails (x i) (h i) (main i) (z i)) (s i)))

theorem visible (hm : Num Γ (fun i => (x i).points.length))
    (hz : Word Γ (fun i => Pullback.coset (x i).stabilizerAction (z i)))
    (hl : Lists h main z Γ) (s : Solvers h main z) (hs : Results h main z Γ s) :
    Word Γ (fun i => Solvable.reply (x i).stabilizerAction (output h main z s i)) :=
  complete (fun i => (x i).stabilizerAction)
    (fun i => (x i).upper_injective.comp (x i).fixedGroup.subtype_injective)
    z (fun i => points (x i) (z i)) (fun i => (selected (x i) (h i) (main i) (z i)).T)
    (fun i => kernelRows (x i) (r := r i) (z i)) (fun i => tails (x i) (h i) (main i) (z i))
    s hm hz hl.1 hl.2 hs

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
