module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Model
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.Ordinary.Residual.Priced
public import Isomorphism.First.Quartic.Ordinary.Residual.Loops
public import Isomorphism.First.Quartic.Ordinary.Layers.Next
public import Isomorphism.First.Quartic.Ordinary.Layers.Access
public import Isomorphism.First.Quartic.Ordinary.Layers.Height

@[expose] public section

/-!
# Installing the two-stage replay on actual visits

Every visited ticket has positive task mass and a good answer at
each reached job. Its top action is part of the wire. The additional
slot invariant concerns the lifts, not the top action. It is stated
for the concrete execution trace rather than for arbitrary tickets
satisfying numerical scope bounds.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.OrdinaryRAM.Components

open GI.RAM GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration.Model (width)
open GI.Quartic.OrdinaryRAM.Regular

variable (base : Raised.Plan) (k : ℕ) (main : GI.CFSG.Factors)

variable (find w : Monomial) (r : Tables.Rates) (c : ℕ → Monomial)
    (get : Sources (tariff base k find w r c) k)

def clipped : Prop :=
  ∀ d (hd : 5 ≤ d) (a : Invocation (install main get d hd))
    (y : Mixed.Ticket a.R (width (tariff base k find w r c d) k)),
    a.visited y → FrameTable.Pointwise y.frame

variable (replay : Layers.Affine.Replay (affine base k main) (priced base k main))
    (clip : clipped base k main find w r c get)

set_option maxHeartbeats 1200000 in
include replay clip in
theorem step :
    Layers.Source.NextWide (onPath base k find w r c main get) := by
  apply Layers.next (Layers.access Layers.heightOperations) replay
  rintro _ ⟨d,hd,a,y,hy,rfl⟩
  let x : Layers.Input := ⟨d,hd,y.job,y.frame,y.exact,a.j.measure⟩
  let s := a.site y
  have hr := Layers.eligible_both x y.positive (clip d hd a y hy)
  have hg : x.accurate (affine base k main) (priced base k main) s.fee s.answer :=
    fun q hq => s.good a.hf q hq
  exact ⟨⟨x,s.fee,s.answer,hr,hg⟩,rfl⟩

end GI.Quartic.OrdinaryRAM.Components
