module

public import Isomorphism.SingleExponential.Auxiliary.Rectangle.Spaces

@[expose] public section

/-!
# Computing the four coefficient actions

First multiply an ambient vector of the relevant basis by each
coefficient. Then project it to the given invariant space and retain
the resulting rows of independent operators in canonical order.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential GI.Auxiliary.SingleExponential.Rectangle
open GI.Position.Batches GI.FiniteAlgebra GI.Faithful Module MulOpposite

open Formula First First.Image GI.RAM.Quartic BasisRAM

namespace Read

variable {α : Type} {Γ : Formula.Context α} {e : α → Entry}
    (h : Read Γ e)
include h

theorem u_action :
    Map Γ (fun i => (e i).aBasis.2) (fun i => rowEndBasis (e i).uBasis.2)
      (fun i => (e i).fixed.rightAct.toLinearMap) := by
  let m := fun i => (e i).aBasis.1
  refine ⟨h.insideA.source,h.insideU.source.endBasis,h.insideA.source.collect _ _ ?_⟩
  have x := h.liftFin m
  exact x.insideU.mulRight (fun _ => Subtype.val_injective)
    (fun z => (e z.1).fixed.rightAct ((e z.1).aBasis.2 z.2)) x.algebra
    (fun z => ((e z.1).aBasis.2 z.2).val) (x.insideA.atBasis Sigma.snd (Num.finIndex Γ m))
    (fun z => (e z.1).fixed.rightAct_apply _)

theorem l_action :
    Map Γ (fun i => (e i).reversed) (fun i => rowEndBasis (e i).lBasis.2)
      (fun i => (e i).fixed.leftAct.toLinearMap) := by
  let m := fun i => (e i).bBasis.1
  refine ⟨h.insideB.source,h.insideL.source.endBasis,h.insideB.source.collect _ _ ?_⟩
  have x := h.liftFin m
  exact x.insideL.mulLeft (fun _ => Subtype.val_injective)
    (fun z => (e z.1).fixed.leftAct ((e z.1).reversed z.2)) x.algebra
    (fun z => ((e z.1).bBasis.2 z.2).val) (x.insideB.atBasis Sigma.snd (Num.finIndex Γ m))
    (fun z => (e z.1).fixed.leftAct_apply _)

theorem post_action :
    Map Γ (fun i => (e i).aBasis.2) (fun i => rowEndBasis (e i).vBasis.2)
      (fun i => (post (e i).fixed).toLinearMap) := by
  let m := fun i => (e i).aBasis.1
  refine ⟨h.insideA.source,h.inside.source.endBasis,h.insideA.source.collect _ _ ?_⟩
  have x := h.liftFin m
  exact x.inside.mulRight (fun _ => Subtype.val_injective)
    (fun z => post (e z.1).fixed ((e z.1).aBasis.2 z.2)) x.algebra
    (fun z => ((e z.1).aBasis.2 z.2).val) (x.insideA.atBasis Sigma.snd (Num.finIndex Γ m))
    (fun _ _ => rfl)

theorem pre_action :
    Map Γ (fun i => (e i).reversed) (fun i => rowEndBasis (e i).vBasis.2)
      (fun i => (pre (e i).fixed).toLinearMap) := by
  let m := fun i => (e i).bBasis.1
  refine ⟨h.insideB.source,h.inside.source.endBasis,h.insideB.source.collect _ _ ?_⟩
  have x := h.liftFin m
  exact x.inside.mulLeft (fun _ => Subtype.val_injective)
    (fun z => pre (e z.1).fixed ((e z.1).reversed z.2)) x.algebra
    (fun z => ((e z.1).bBasis.2 z.2).val) (x.insideB.atBasis Sigma.snd (Num.finIndex Γ m))
    (fun _ _ => rfl)

theorem rightScreen : Screen Γ (fun i => (e i).rightExt) :=
  ⟨h.insideU.source,BasisRAM.range (fun i => (e i).fixed.rightAct) h.u_action⟩

theorem leftScreen : Screen Γ (fun i => (e i).leftExt) :=
  ⟨h.insideL.source,BasisRAM.range (fun i => (e i).fixed.leftAct) h.l_action⟩

theorem post_image :
    Map Γ (fun i => (e i).postBasis.2) (fun i => rowEndBasis (e i).vBasis.2)
      (fun i => (A (e i).fixed).val.toLinearMap) :=
  BasisRAM.range (fun i => post (e i).fixed) h.post_action

theorem pre_image :
    Map Γ (fun i => (e i).preBasis.2) (fun i => rowEndBasis (e i).vBasis.2)
      (fun i => (B (e i).fixed).val.toLinearMap) :=
  BasisRAM.range (fun i => pre (e i).fixed) h.pre_action

end Read

end GI.RAM.Auxiliary.SingleExponential.Components
