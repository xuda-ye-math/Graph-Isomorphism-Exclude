module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Response

@[expose] public section

/-!
# The last bind of a chart program

The transcript need not represent a correct answer. The final bind
packs whatever the transcript returns into a compact coset in the
same chart. The separate expansion lemma allows us to work with
actions before they are installed in a recursive program.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

variable {j : Internal d} {R : Frame j}

def Small (P : Plan R t e hd k) (f : R.ShortAnswers t.rules) (bound : ℕ)
    (z : (extraJobs R t e hd k).Job) (act : Step P z) :=
  ((packetAt z).output (act.body.run f)).length ≤ bound

theorem installed_short {bound : ℕ} (z : a.X.Job) (act : Step a.P z)
    (he : a.P.expand (.inr z) (a.P.recall (.inr z)) = act.body)
    (h : Small a.P a.f bound z act) : Short a bound z := by
  unfold Short
  erw [a.P.unfold_execute (.inr z),he]
  exact h

def FitsBudget {α : Type} (reply : α → Bits) (p : R.ShortProgram t.rules α)
    (f : R.ShortAnswers t.rules) (bound : ℕ) := (reply (p.run f)).length ≤ bound

theorem priced {P : Plan R t e hd k} {f : R.ShortAnswers t.rules} {bound : ℕ}
    {z : (extraJobs R t e hd k).Job} {act : Step P z}
    (h : FitsBudget (t := t) (packetAt z).output act.body f bound) :
    Small P f bound z act := h

theorem last_bind {u v : ℕ} {H Q I : Type} [Group H] [Group Q] [DecidableEq H] {m : ℕ}
    (C : GI.Abelian.Preliminary.Cover.Chart H Q I m) (h : m ≤ (N^v)^8)
    (p : R.ShortProgram t.rules (Tables.Answer H)) (f : R.ShortAnswers t.rules) :
    FitsBudget (t := t) (chartReply C) (p.bind fun r => .done (C.packed r)) f (output u v N) := by
  unfold FitsBudget
  rw [Query.run_bind,Query.run]
  exact (response_length C.view.ρ.toPerm _ (C.packed_compact _)).trans
    ((coset_mono h).trans (Nat.le_add_left _ _))

end GI.Quartic.Large.Linear.Jobs.Visible.Limits
