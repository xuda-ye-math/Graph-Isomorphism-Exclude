module

public import Isomorphism.LogSquared.LinearRAM.Ready

@[expose] public section

/-! # Reducing the top-only contract to the exact projected transcript -/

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
open LivePlay
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)

    {ι : Type} {y : ι → Wire.Job}
    (h : ∀ t, Stair.Hard (y t).F (y t).hd (Top.policy A D))
    (E : ∀ t, AuxWire (netAt (networks main cov pol B r A D a b) (y t) (h t)).X)
    (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
local notation "office" => fun t => root main cov pol B r A D a b (y t) (h t) (E t) P f e

def atTop (main : GI.CFSG) (port : Sweep.Port) (u : StageInput) (q : Item u.F u.hd)
    (req : Equations.Request q 0) (ho : q.task.topOnly u.F)
    (out : (req.through u.ht ho).frame.Raw) (s : Script) : Prop :=
  RecoveryPlay.Receipt main .top depth port
    (GI.RAM.First.Quartic.Inflation.Affine.packet (q.task.top u.F).range.subtype
      (req.through u.ht ho).job) s (GI.RAM.First.Quartic.Inflation.Solvable.reply (q.task.top u.F).range.subtype out)

include hf in
theorem high {C : ι → Contracts} (render : RecoveryPlay.Renders)
    (eq : ∀ i, (C i).top = atTop main ((office) i)) :
    LivePlay.High (degrees y) C (saved y) := by
  intro β Δ p data only hw out ok
  have k := ready (y := y) main cov pol B r A D a b h E P f e hf data
  apply k.play render main .top depth hw
  intro i
  have t := ok i
  rw [eq] at t
  exact t

end GI.LogSquared.Wide.Wire.LinearPlay
end
