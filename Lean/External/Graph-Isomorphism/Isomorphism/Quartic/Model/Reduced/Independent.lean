module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GITheory.FPT.Classification
public import Isomorphism.Quartic.Model.Reduced.Starts

@[expose] public section

/-!
# Independent implementations for the installed graph reduction

The active arm needs its own code and the saved-word allowance of the
installed layer routine. It need not be given the initializers, auxiliary
blocks or a controller containing itself. Each existential below chooses
its programs before the degree, the invocation and the available credit.
-/

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Model.Reduced.Installed

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular GI.Quartic.Large.Linear

variable (main : GI.CFSG.Factors)

section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

def InitializersExist : Prop :=
  ∃ first last : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y →
      Comparison.Starts (a.site y) first last GI.Enumeration.Table.reserve ((layerRoutine main).fee N) N

def ExecutesEquation (v : Routine) (a : Site) (N : ℕ)
    {α : Type} {ok : α → Prop} {guard : Prop} {mass eqns work calls : ℕ}
    (z : Payload α) (g : Branch.Fragment a.go α ok guard mass eqns work calls) : Prop :=
  Run a.visible a.P a.f a.node GI.Enumeration.Table.reserve a.d v.code z.input (z.reply (g.body.run a.f))
    (g.visits a.f) (g.body.requests a.f) ((layerRoutine main).fee N) (v.fee N)

structure EquationsAt (v : Routine) (a : Site) (N : ℕ) : Prop where
  direct : ∀ q, Remaining.direct (.affine q) ∈ a.path →
    ExecutesEquation main v a N (Jobs.affinePacket a.j.measure q)
      (a.primary.resolve a.rest.active q)
  copy : ∀ z q, Remaining.double z (.affine q) ∈ a.path →
    ExecutesEquation main v a N (Jobs.affinePacket a.j.measure q)
      ((a.secondary z).resolve (a.rest.activeCopy z) q)

def ActiveRoutineExists : Prop :=
  ∃ v : Routine, ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
    a.credit ≤ N → ∀ y, a.visited y → EquationsAt main v (a.site y) N

def AuxiliaryBlocksExist : Prop :=
  ∃ (blocks : Jobs.Kind → Block) (C r : ℕ),
    ∀ d (hd : 5 ≤ d) (a : Invocation (installedAt main d hd)) (N : ℕ),
      a.credit ≤ N → Jobs.Visible.ActiveCases a GI.Enumeration.Table.reserve blocks (C * N ^ r)

/-- Both sides require the same ordered visits, requests, replies and fees. -/
theorem implementations_iff :
    (∃ B : StartRoutines, StartsReady main B) ↔
      InitializersExist main ∧ ActiveRoutineExists main ∧ AuxiliaryBlocksExist main := by
  constructor
  · rintro ⟨B, h⟩
    refine ⟨⟨B.first, B.last, h.starts⟩, ⟨B.active, ?_⟩,
      ⟨B.extra, B.coefficient, B.exponent, h.extra⟩⟩
    intro d hd a N hN y hy
    have k := h.active d hd a N hN y hy
    exact ⟨k.direct, k.copy⟩
  · rintro ⟨⟨first, last, h⟩, ⟨active, k⟩, ⟨extra, C, r, l⟩⟩
    refine ⟨⟨first, last, active, extra, C, r⟩, h, ?_, l⟩
    intro d hd a N hN y hy
    have t := k d hd a N hN y hy
    exact ⟨t.direct, t.copy⟩

end

open scoped GI.Quartic.OrdinaryRAM.DirectTiming

theorem enumeration_of_implementations (rows : InitializersExist main)
    (active : ActiveRoutineExists main) (extra : AuxiliaryBlocksExist main) : UniformEnumerationGI := by
  obtain ⟨B, h⟩ := (implementations_iff main).mpr ⟨rows, active, extra⟩
  exact enumeration_of_starts main B h

end GI.Quartic.Model.Reduced.Installed
