module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.RowProgram.Compile
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Read
public import Isomorphism.First.Quartic.Ordinary.RowReturn.Finish

@[expose] public section

/-!
# Physical last instruction of each comparison

The final decoder receives precisely the tagged state and the retained
root record. Its program is fixed before the degree, the invocation and
the final state. Both late cases use the same program.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Comparison

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.Quartic.Aligned.Common
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Linked
open GI.Quartic.Large.Replay (record)
open GI.Quartic.OrdinaryRAM.Regular.Rows (Instance Measured)

structure Entry (b : Bool) where
  x : Instance b
  positive : 0 < x.F.m
  pointwise : FrameTable.Pointwise x.F

variable {b : Bool} (o : First.Quartic.Inflation.Affine.Height.Operations)

include o in
theorem stored {α : Type} {Γ : Formula.Context α} {x : α → Entry b} {s : α → Bits}
    (hd : Num Γ (fun i => (x i).x.d)) (hw : Num Γ (fun i => Timing.work (x i).x.d))
    (h : Word Γ (fun i => record (s i) (x i).x.visible)) :
    Measured Γ (fun i => (x i).x) ∧ Word Γ s := by
  obtain ⟨hs,hx⟩ := Fields.split (w := s) (tail := fun i => (x i).x.visible)
    (h.drop (Num.const _ 1))
  exact ⟨Measured.read hd hw hx (fun i => (x i).positive) (fun i => (x i).pointwise) o,hs⟩

namespace Entry

variable (r : Entry b)

abbrev A := r.x.s.left r.x.w
abbrev B := r.x.s.right r.x.w

abbrev Early := Answer (r.A.Pairs r.B)
abbrev Late := Answer (r.A.Product r.B)

def earlyState (z : r.Early) := QuarticJoined.reply (r.A.pairNumbered r.B) z
def lateState (z : r.Late) := QuarticJoined.reply (r.A.covers r.B) z

def earlyFinal (z : r.Early) := Rows.reply r.x.s r.x.w (r.A.recover r.B z)
def lateFinal (z : r.Late) := Rows.reply r.x.s r.x.w (r.A.returnPairs r.B z)

end Entry

variable (k : ℕ)

include o

theorem early_finish : ∃ p : Code, ∀ (r : Entry false) (z : r.Early),
    p.Runs k r.x.d (record (r.earlyState z) r.x.visible) (r.earlyFinal z) := by
  let T := Σ r : Entry false, r.Early
  let d := fun i : T => i.1.x.d
  let v := fun i : T => record (i.1.earlyState i.2) i.1.x.visible
  let out := fun i : T => i.1.earlyFinal i.2
  obtain ⟨h,hz⟩ := stored o (x := fun i : T => i.1) (s := fun i => i.1.earlyState i.2)
    (Code.degree d v) (Code.work d v) (Code.read d v)
  obtain ⟨p,run⟩ := Code.compile d v k (fun i => i.1.x.hd) out (h.early o Sigma.snd hz)
  exact ⟨p,fun r z => run ⟨r,z⟩⟩

theorem late_finish : ∃ p : Code, ∀ (r : Entry true) (z : r.Late),
    p.Runs k r.x.d (record (r.lateState z) r.x.visible) (r.lateFinal z) := by
  let T := Σ r : Entry true, r.Late
  let d := fun i : T => i.1.x.d
  let v := fun i : T => record (i.1.lateState i.2) i.1.x.visible
  let out := fun i : T => i.1.lateFinal i.2
  obtain ⟨h,hz⟩ := stored o (x := fun i : T => i.1) (s := fun i => i.1.lateState i.2)
    (Code.degree d v) (Code.work d v) (Code.read d v)
  obtain ⟨p,run⟩ := Code.compile d v k (fun i => i.1.x.hd) out (h.late o Sigma.snd hz)
  exact ⟨p,fun r z => run ⟨r,z⟩⟩

end GI.Quartic.OrdinaryRAM.Regular.Comparison

