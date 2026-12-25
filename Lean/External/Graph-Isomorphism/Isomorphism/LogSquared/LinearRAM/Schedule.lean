module

public import Isomorphism.LogSquared.LiveRAM.Network

@[expose] public section

/-! # Chronological substitution along the visited marked tickets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

variable {I Y : Type} {Ans : I → Type} (S : Schedule (ordinaryCalls N h z) Ans)
    (p : Query Ans Y) (path : I → Script)
    {good : Y → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (D : Fragment (ordinaryCalls N h z) Y good guard mass eqns work calls)
local notation "supply" => x.supply P f e

def Records : Prop :=
  ∀ i ∈ S.trace p supply, Keeps N h P f e z extra (S.part i) ∧
    Local.Reports (encoding N h E).wire (networkTree N h).program supply (S.part i) (path i)

theorem substitute
    (body : D.body = p.substitute S.apply)
    (children : D.visits supply = S.visits p supply)
    (ok : Records N h E P f e z extra S p path)
    (spec : Y → Script → Prop)
    (done : spec (p.run (S.answer supply)) (events p (S.answer supply) path)) :
    Supported N h E P f e z extra D spec := by
  constructor
  · intro v hv
    rw [children] at hv
    obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp hv
    exact (ok i hi).1 v hv
  · refine ⟨events p (S.answer supply) path,?_,?_⟩
    · unfold Local.Reports
      rw [body,children]
      exact Local.Capture.substitute p S.apply (v := fun i => (S.part i).visits supply)
        (s := path) (fun i hi => (ok i hi).2)
    · rw [body,Query.run_substitute]
      exact done

end GI.LogSquared.Wide.Wire.LinearPlay
end
