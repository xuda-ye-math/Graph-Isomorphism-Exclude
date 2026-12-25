module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.Ambient

@[expose] public section

/-!
# Reading the local widths and ambient motions from a roster

The ambient list supplies both the permutation domain and one motion
per matrix. At each slot the local list length gives the scan bound.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open Mixed.EvaluationRAM Mixed.EvaluationRAM.Header

namespace Mixed.EvaluationRAM.Header.Indexed

variable {α : Type} {Γ : Formula.Context α} {x : α → Cell} (a : Indexed Γ x)
include a

theorem widths : Num (Γ.bindFin fun i => (x i).size)
    (fun j => ((x j.1).D.localList ((x j.1).slot j.2)).length) :=
  a.length (under Γ fun i => (x i).size) (fun j => (x j.1).slot j.2) (allSlots (Γ := Γ) (x := x))

theorem motions : Motion (Γ.bindFin fun i => (x i).D.ambient.length)
    (x ∘ Sigma.fst) (fun j => (x j.1).D.ambient.get j.2) :=
  (a.weaken (under Γ fun i => (x i).D.ambient.length)).motion Sigma.snd (Num.finIndex _ _)

end Mixed.EvaluationRAM.Header.Indexed

end GI.RAM.First.Quartic.Inflation.Affine
