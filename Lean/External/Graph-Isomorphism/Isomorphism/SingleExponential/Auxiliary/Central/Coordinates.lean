module

public import GIMachine.Auxiliary.SingleExponential.Central.Choices
public import Isomorphism.SingleExponential.Auxiliary.Central.Canonical
public import Isomorphism.SingleExponential.Auxiliary.Double.Read
public import GIMachine.Quartic.Affine.Nonunit.Find

@[expose] public section

/-!
# Native coordinates in the two-correction input

Both APIs use the given prime-field expansion, with the original
algebra action and native basis unchanged.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

open Elimination Module ExtensionRows

namespace Job

variable (j : Job)

abbrev ground : Lifts.Ground where
  p := j.p
  F := j.F
  k := j.k
  e := j.e

abbrev baseSpace : Lifts.Native j.ground where
  V := j.V
  m := j.q.n
  basis := j.q.b

abbrev liftSpace := j.baseSpace.liftSpace j.positive

end Job

namespace Read

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Read Γ x)

include h

theorem baseSpace : Lifts.Native.Visible Γ (fun i => (x i).baseSpace) := ⟨h.field,h.native⟩

theorem liftSpace : Lifts.Visible Γ (fun i => (x i).liftSpace) :=
  h.baseSpace.liftSpace (fun i => (x i).positive)

theorem canonical (u : ∀ i, (x i).liftSpace.operators) (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op (Central.canon (x i).q.b (x i).nativeZero (u i))) :=
  h.baseSpace.canonical (fun i => (x i).positive) u hu

theorem matched (g : ∀ i, (x i).G) (u : ∀ i, (x i).liftSpace.operators)
    (hg : ∀ i, Model.Matches (x i).q.P.D.action (g i) (u i))
    (hu : Word Γ (fun i => (x i).op (u i))) :
    Word Γ (fun i => (x i).op ((x i).choice.matrix (g i))) :=
  (h.canonical u hu).congr fun i =>
    congrArg (x i).op (Central.canonical _ _ _ _ (x i).q.P.D.one _ (hg i))

end Read

end GI.RAM.Auxiliary.SingleExponential.Double
