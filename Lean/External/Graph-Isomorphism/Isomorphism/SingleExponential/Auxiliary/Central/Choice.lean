module

public import Isomorphism.SingleExponential.Auxiliary.Central.Coordinates
public import GIMachine.Auxiliary.SingleExponential.Central.Problem

@[expose] public section

/-!
# Projective evaluation before the series reduction

The input contains the matrices of the compressed list in order.
Normalize them over their native field and retain that convention
throughout the permutation sift. This also covers coset tails outside
the subgroup on which sign correction is available.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Double

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches
open scoped GI.RAM.Auxiliary.SingleExponential.Double.Job

namespace Job

variable (j : Job)

abbrev ordered := Lifts.view j.u j.faithful

theorem ordered_act : j.ordered.act = j.u := Lifts.view_act j.u j.faithful

abbrev evaluation : Evaluate.Model where
  v := j.ordered
  tag g := j.op (j.choice.matrix g)
  cap := j.liftSpace.opCap
  bound _ := j.liftSpace.op_length _

end Job

namespace Read

variable {α : Type} {Γ : Formula.Context α} {x : α → Job} (h : Read Γ x)

include h

theorem choiceMul (g t : ∀ i, (x i).G)
    (hg : Word Γ (fun i => (x i).evaluation.tag (g i)))
    (ht : Word Γ (fun i => (x i).evaluation.tag (t i))) :
    Word Γ (fun i => (x i).evaluation.tag (g i * t i)) :=
  h.matched (fun i => g i * t i) _
    (fun i => ((x i).choice.valid _).mul ((x i).choice.valid _))
    (h.liftSpace.opMul (fun i => (x i).choice.matrix (g i))
      (fun i => (x i).choice.matrix (t i)) hg ht)

theorem choiceInv (g : ∀ i, (x i).G) (hg : Word Γ (fun i => (x i).evaluation.tag (g i))) :
    Word Γ (fun i => (x i).evaluation.tag (g i)⁻¹) :=
  h.matched (fun i => (g i)⁻¹) _
    (fun i => Model.Matches.inv (x i).q.P.D.one ((x i).choice.valid _))
    (h.liftSpace.opInv (fun i => (x i).choice.matrix (g i)) hg)

theorem choiceOps (hd : Num Γ (fun i => (x i).degree)) :
    Evaluate.Operations Γ (fun i => (x i).evaluation) where
  degree := hd
  capacity := h.liftSpace.opCap
  one := h.liftSpace.opOne.congr fun i => congrArg (x i).op (x i).choice.one.symm
  multiply Δ e r hr := choiceMul (x := fun i => x (e i)) (h.pull (Δ := Δ) e r hr)
  invert Δ e r hr := choiceInv (x := fun i => x (e i)) (h.pull (Δ := Δ) e r hr)

theorem tagged :
    Evaluate.Tagged Γ (fun i => (x i).evaluation) (fun i => (x i).listed) := by
  apply Evaluate.Tagged.make
  · apply Word.congr h.labels
    intro i
    exact congrArg (Codec.permutation (x i).degree).list.put
      (congrArg (fun f : (x i).G →* Perm (x i).degree => (x i).listed.map f)
        (x i).ordered_act.symm)
  let m := fun i => (x i).listed.length
  let g := fun z : Σ i, Fin (m i) => (x z.1).listed.get z.2
  have he := series_entries (f := fun i r => (x i).lift ((x i).listed.get r)) h.lifts
  exact canonical (x := fun z : Σ i, Fin (m i) => x z.1) (h.liftFin m)
    (fun z => rowUnit ((x z.1).q.P.D.action.act (g z))) he

theorem choice (hd : Num Γ (fun i => (x i).degree))
    (g : ∀ i, (x i).G) (hg : Scan.Table Γ (fun i => (x i).u (g i))) :
    Word Γ (fun i => (x i).op ((x i).choice.matrix (g i))) := by
  refine Evaluate.evaluate (h.choiceOps hd) h.tagged (fun i => (x i).top) g ?_
  apply Word.congr hg
  intro i
  exact congrArg (Codec.permutation (x i).degree).put
    (DFunLike.congr_fun (x i).ordered_act.symm (g i))

end Read

end GI.RAM.Auxiliary.SingleExponential.Double
