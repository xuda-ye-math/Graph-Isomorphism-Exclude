module

public import Isomorphism.LogSquared.FrameRAM.ProfileBound
public import Isomorphism.LogSquared.FrameRAM.CoreClose
public import GIReduce.LogSquared.Positions.TreeDualPanelTurn

@[expose] public section

/-! # A strict frame leads to a level returning its complete answer -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open DualAxis GI.Service GI.LogSquared.Models
open FrameTree FrameTree.Levels

variable {r W u : ℕ} (v : Node) (a : Profile.Record v.profile r W u)


def frameData : FrameData v.v a.Z a.B W u :=
  ⟨a.atlas,a.action,a.width,a.score⟩

def panelDomain : Domain v.H (Fin v.degree) where
  ρ := RightAction.ofPerm v.act
  faithful := by rw [RightAction.toPerm_ofPerm]; exact v.faithful
  points := List.finRange _
  covers := List.mem_finRange
  nodup := List.nodup_finRange _

abbrev Turn := Level v.p r (v.frameData a).width (u/2) a.Z v.v.Certificate
  (levelLimit r (v.frameData a).width * v.v.d)

local notation "pass" => RightAction.toPerm (perm v.v.q.incl)
local notation "mark" => named v.v.P.L v.v.q.incl

theorem turn (main : CFSG) (c : CoverFacts) (hr : highThreshold ≤ r)
    (ht : DualAxis.threshold ≤ v.z.t) (h : v.StrictInput) : Nonempty (v.Turn a) := by
  classical
  let _ := Finite.of_injective _ v.faithful
  let _ : ∀ i, Finite ((mark).E i) := v.v.P.fields
  let f := label v.v.q.incl
  have hj : ∀ x, (pass).rangeRestrict x = 1 → (∀ i, f i x = 1) → x = 1 := fun x hx =>
    (labeled v.v.P.L v.v.q.incl v.v.q.injective).detect x (congrArg Subtype.val hx)
  have gap : Gap (mark) (pass).rangeRestrict.ker v.z.t := by
    rw [MonoidHom.ker_rangeRestrict]
    exact h
  obtain ⟨l⟩ := actual_level f (fun i => ((v.frameData a).atlas.slots i).matrix)
    (pass).rangeRestrict (mark) main c hr (fun i => ((v.frameData a).atlas.slots i).width)
    (fun i => ((v.frameData a).atlas.slots i).central) v.v.q.task v.left v.right v.panelDomain (v.frameData a).passive
    (le_refl (v.frameData a).width) (v.frameData a).kernel ht hj gap
  rw [v.v.q.size] at l
  exact ⟨l.returnAs id (Nat.div_le_div_right (v.frameData a).score)⟩

end Node

end GI.LogSquared.FrameRAM
end
