module

public import Isomorphism.LogSquared.LightRAM.RepairTails
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Linear.Solver

@[expose] public section

/-! # Return the exact expanded linear answer to the two-block representation -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination
open GI.RAM.Auxiliary.SingleExponential

namespace Repair

def Requests (aux : Solver) :=
  ∀ {α : Type} {Γ : Formula.Context α} {t : α → Patch} (h : Data aux Γ t)
    (r : ∀ i, (t i).S), Scan.Table Γ (fun i => (t i).u (r i)) →
      LinearRAM.Input Γ (fun i => (t i).call (h.visible.ordered i) (r i))

namespace Data

variable {α : Type} {Γ : Formula.Context α} {t : α → Patch} {aux : Solver}
    (h : Data aux Γ t) (r : ∀ i, (t i).S)
include h

theorem selected_tables :
    PermList Γ (fun i => ((t i).question (r i)).generators.map
      ((t i).call (h.visible.ordered i) (r i)).act) := by
  have hw := h.project.list (fun i => (t i).C.generators) h.selected
  apply Word.congr hw
  intro i
  dsimp only
  rw [(t i).question_act]
  exact congrArg (Codec.permutation _).list.put
    (SelectionRAM.internal_numbered (t i).points (t i).C.generators).symm

theorem answer (hr : Scan.Table Γ (fun i => (t i).u (r i))) (run : Requests aux) :
    Word Γ (fun i => Pullback.reply (t i).w ((t i).reply (r i))) := by
  let a := fun i => (t i).call (h.visible.ordered i) (r i)
  let q := fun i => (t i).question (r i)
  have inp := run h r hr
  have raw : Word Γ (fun i => Pullback.reply (a i).act (a i).run.answer) :=
    LinearRAM.serves a inp
  have conv : Convert Γ (fun i => (a i).act) (fun i => (t i).w) := by
    simp only [a]
    exact h.extend.comp (fun i => (t i).T.subtype)
  exact GI.RAM.QuarticProjection.Cyclic.shorten
    (fun i => (t i).w) (fun i => (t i).faithfulT)
    (fun i => Sift.fastMember (q i).faithful (q i).points)
    (fun i => Sift.fastMember_correct _ (q i).injective _ (q i).complete)
    (fun i => (a i).run.answer) h.degree (conv.reply _ raw)

end Data
end Repair

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
