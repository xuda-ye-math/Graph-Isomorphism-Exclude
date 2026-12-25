module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Branch
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Columns

@[expose] public section

/-!
# The common packet for a genuine homogeneous split

A scene remembers where this call occurs. The input formulas consume
only the vector data and the matrices of the selected projections.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.Split

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.Quartic.OrdinaryRAM.Regular.Layers
open scoped IsMulCommutative GI.Faithful.Layer.Slice

structure Scene where
  d : ℕ
  hd : 5 ≤ d
  t : Raised.Plan
  e : ℕ
  k : ℕ
  U : Installation t e hd k
  a : Invocation U
  z : a.X.Job
  c : Port z
  r : c.job.problem.Restriction
  selected : c.job.problem.findCore = .inr r

namespace Scene

variable (x : Scene)

abbrev parent := Jobs.Visible.recursive x.c.job
abbrev N := x.c.job.frame
abbrev A := x.c.job.problem
abbrev pair := x.c.job.pair
abbrev T := x.r.branch
abbrev b := x.T.b
abbrev S := x.T.system
abbrev I := Fin x.b
abbrev base : x.I := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) x.T.many⟩
abbrev matrices := List.ofFn (fun i : x.I => linearRows x.N (x.S.cut i))
abbrev action := branch x.a x.c x.r

end Scene

structure Input {α : Type} (Γ : Formula.Context α) (x : α → Scene) : Prop where
  data : Jobs.Transport.Data Γ (fun i => (x i).parent)
  cuts : Word Γ (fun i => Codec.nat.list.list.list.put (x i).matrices)

namespace Input

variable {α β : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Input Γ x)

include h

theorem pull {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ j a, Δ.val (r j) a = Γ.val j (e a)) :
    Input Δ (fun i => x (e i)) :=
  ⟨Jobs.Transport.Data.of_word (h.data.word.pull e r he),h.cuts.pull e r he⟩

theorem reindex (e : β → α) : Input (Γ.reindex e) (fun i => x (e i)) :=
  h.pull e id (fun _ _ => rfl)

end Input

end GI.Quartic.Large.Linear.Jobs.VectorRAM.Split
