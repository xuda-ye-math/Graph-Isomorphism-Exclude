module

public import Isomorphism.LogSquared.ReplayRAM.AssemblyLarge
public import Isomorphism.LogSquared.ReplayRAM.AssemblyWide

@[expose] public section

/-! # Use one implementation for graph recovery and explicit actions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Replay
open GI.RAM GI.RAM.First GI.RAM.Driver
open GI.LogSquared.Feedback GI.LogSquared.CoreRAM

open GI.RAM.Formula GI.RAM.First.Labels
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful GI.Faithful.Ordinary GI.Bound
open GI.LogSquared.Wide
open GI.LogSquared.Wide.Wire (Family Projections Projector Responses WholeJob Site Phase)
namespace Assembly

variable {c : Rules} {w e : ℕ} (S : Assembly c w e)

def reserve {k l : ℕ} (le : k ≤ l) (pj : Projector S.proj l) : Projector S.proj k where
  code := pj.code
  a := pj.a
  b := pj.b
  run d hd N t h s hs clean :=
    pj.run d hd N t h s (fun i hi => hs i (by omega)) clean

theorem port (pj : Projector S.proj 43) {p : Program}
    (leaf : LogSquaredWindow.Implements 107 S.leaf p)
    (a : S.CutVisible) (b : WholeJob.Visible S.family S.proj S.f e) :
    Nonempty (Wide.Wire.FaithfulPort S.f 41) := by
  obtain ⟨E,bill⟩ := ProgramPath.installed (S.tools (k := 41) pj) leaf (S.play a b) S.counted
  exact S.source.fixed.port E bill

theorem joint (main : GI.CFSG) (pj : Projector S.proj 43) {p : Program}
    (leaf : LogSquaredWindow.Implements 107 S.leaf p)
    (a : S.CutVisible) (b : WholeJob.Visible S.family S.proj S.f e) :
    (∃ g x y, FullBound g x y ∧ LogSquared.Measured g x y) ∧ Nonempty (Explicit.Wire.Service 39) := by
  obtain ⟨F⟩ := S.port pj leaf a b
  exact ⟨GraphRAM.joint main.factors F S.good,
    Wide.Wire.service (k := 39) S.family S.proj S.f e S.good
      (S.reserve (by decide) pj) F b⟩

end Assembly

end GI.LogSquared.Replay
end
