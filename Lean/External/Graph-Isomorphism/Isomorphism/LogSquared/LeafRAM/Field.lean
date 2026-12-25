module

public import Isomorphism.LogSquared.LeafRAM.Reach
public import GIMachine.Quartic.Affine.Scalars.Visible

@[expose] public section

/-! # Writing the endomorphism field in prime-field coordinates -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4400
set_option exponentiation.threshold 4096

namespace GI.LogSquared.Wide.Wire.LeafPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay GI.LogSquared.Models
open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.LogSquared.CoreRAM
open GI.Vector.Affine.Frame.Chief
open GI.RAM.Quartic.Aligned.Common

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {k : ℕ}
variable (main : GI.CFSG) (c : CoverFacts) (pol : PolarFacts)

open GI.RAM.First.Labels CoordinatePlay
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical
open GI.FiniteAlgebra GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine
open GI.Vector.Coordinates.Decompose.Effective

open GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame.Coordinate
open GI.Vector.Coordinates

namespace Root

variable (x : Root)

abbrev rank := x.last.child.scalarDegree

abbrev scalar := x.last.child.powerBase.K

abbrev basis := x.chief.scalarBasis

abbrev row := Elimination.row (Coordinates.fromBasis x.basis).tests

def matrix (i : Fin x.rank) :=
  Elimination.row x.last.child.coords.endomorphisms.tests
    (x.chief.scalars.symm (x.basis i)).val

def line (i : Fin x.rank) :=
  Driver.frame (x.matrix i) ++ fields (List.ofFn fun j : Fin x.rank => x.row (x.basis i * x.basis j))

def field :=
  header x.p (header x.rank (Driver.frame (x.row 1) ++ fields (List.ofFn x.line)))

variable {z : α → Root} (h : Word Γ (fun i => (z i).packet))
include h

theorem readLine (i : ∀ a, Fin (z a).rank) (hi : Num Γ (fun a => (i a).val)) :
    Word Γ (fun a => (z a).line (i a)) := by
  have d := (data (z := z) h).child
  have w := d.scalarBasis (fun a => (z a).chief)
  have u := w.entry i hi
  have r := d.scalarMatrix (fun a => (z a).chief) (fun a => (z a).basis (i a)) u
  apply (Fields.frame_word r).append
  let n := fun a => (z a).rank
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  refine Fields.tabulate (n := n)
    (f := fun a j => (z a).row ((z a).basis (i a) * (z a).basis j)) w.size ?_
  have ww := w.weaken inc
  have lifted := Word.weaken u inc
  exact ww.mul (fun a => (z a.1).basis (i a.1)) (fun a => (z a.1).basis a.2)
    lifted (ww.entry Sigma.snd (Num.finIndex Γ n))

theorem readField : Word Γ (fun a => (z a).field) := by
  have w := (data (z := z) h).child.scalarBasis (fun a => (z a).chief)
  apply w.prime.put.append
  apply w.size.put.append
  apply (Fields.frame_word w.one).append
  let n := fun a => (z a).rank
  let inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have lifted := Word.weaken h inc
  have lines := readLine (z := fun a : Σ a, Fin (n a) => z a.1)
    lifted Sigma.snd (Num.finIndex Γ n)
  exact Fields.tabulate (n := n) (f := fun a => (z a).line) w.size lines

end Root

end GI.LogSquared.Wide.Wire.LeafPlay
end
