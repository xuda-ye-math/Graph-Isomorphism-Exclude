module

public import Isomorphism.LogSquared.CompactRAM.Bounds

@[expose] public section

/-! # The origin equality for the actual zero-threshold network -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CompactPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.First.Quartic.Inflation.Affine
open GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build (cover wire view)
open GI.Vector.Affine (Principal)
open GI.LogSquared.Feedback

open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k : ℕ}

variable {α : Type} {Γ : Formula.Context α}

open GI.Bound GI.LogSquared.Models GI.LogSquared.Coordinates.Native
open GI.Faithful.Ordinary GI.LogSquared.Wide.Focused Track
variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A C : Monomial) (a b : ℕ)

abbrev solver : Job.Link.Solver 0 := fun d => Top.compact main cov pol B d 0

theorem priced (d : ℕ) :
    GI.LogSquared.Affine.Priced (solver main cov pol B d) (Top.smallA 0 B.fee) (Top.smallB 0 B.fee) :=
  Top.compact_priced main cov pol B d 0

abbrev networks (d : ℕ) (hd : 5 ≤ d) :=
  Top.allFrames main hd cov pol B r A C a b 0

variable (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A C))
    (z : x.OrdinaryAt depth)
local notation "N" => netAt (networks main cov pol B r A C a b) x h
local notation "go" => Job.ordinaryCalls N h z

def Linked (next : Equations.Both z go x.hd 0 (Cost.workFee x.j (pendingWork r b))
    (Cost.limit x.j (calls r))) : Prop :=
  Job.pending N h z =
    Equations.pending (Cost.workFee x.j b) r a main z A C order breadth le_rfl (pay b x)
      go x.hd enough (solver main cov pol B x.d) (priced main cov pol B x.d)
      (comparison r a b B.fee) (frequency r) (exponent r a b B.fee) next

set_option maxHeartbeats 850000 in
def aligned : {next // Linked main cov pol B r A C a b x h z next} := by
  unfold Linked
  dsimp only [Job.pending,netAt,networks,Top.allFrames,Top.search,Top.threshold,
    Top.synchronized,Top.recursive,Top.matched,Top.staged,Top.assemble,
    Top.dispatch,Top.fromLinear,Top.fromCells,Top.ready,Top.install,
    VectorRoute.install,Equations.network]
  exact ⟨_,rfl⟩

def continuation : Equations.Both z go x.hd 0 (Cost.workFee x.j (pendingWork r b))
    (Cost.limit x.j (calls r)) := (aligned main cov pol B r A C a b x h z).1

theorem linked : Linked main cov pol B r A C a b x h z
    (continuation main cov pol B r A C a b x h z) :=
  (aligned main cov pol B r A C a b x h z).2

end GI.LogSquared.Wide.Wire.CompactPlay
end
