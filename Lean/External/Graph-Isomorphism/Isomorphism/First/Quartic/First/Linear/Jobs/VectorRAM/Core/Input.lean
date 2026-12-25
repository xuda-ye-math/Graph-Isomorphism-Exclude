module

public import Isomorphism.LogSquared.CoreRAM.Clock
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Select
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Columns

@[expose] public section

/-!
# Visible data for the homogeneous core search

The procedure sees a relative action through its generator rows,
the two nonzero vectors, the degree parameter and its public scale.
The split case returns the actual projections indexed by the chosen
block system. The terminal case returns lifts in the original cover.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Core

open GI.RAM.First GI.RAM.First.Image
open GI.Vector.Homogeneous

variable {α β : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}

structure Input (Γ : Context α) (x : α → Jobs.Transport.Query) : Prop where
  five : ∀ i, 5 ≤ (x i).d
  live : ∀ i, ¬(x i).trivial
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => GI.LogSquared.CoreRAM.Clock.work (x i).d)
  data : Jobs.Transport.Data Γ x

theorem Input.reindex (h : Input Γ x) (f : β → α) :
    Input (Γ.reindex f) (fun i => x (f i)) :=
  ⟨fun i => h.five (f i),fun i => h.live (f i),h.degree.reindex f,h.scale.reindex f,
    Jobs.Transport.Data.of_word (h.data.word.reindex f)⟩

abbrev Result (q : Jobs.Transport.Query) :=
  Σ C : GI.Vector.Homogeneous.Split.Cyclic q.A.top.ker q.d q.u, q.A.LiftList C

def Divides (q : Jobs.Transport.Query) : Prop := ∃ r, q.A.findCore = .inr r

abbrev matrices (q : Jobs.Transport.Query) (r : q.A.Restriction) :=
  List.ofFn fun j : Fin r.branch.b => linearRows q.N (r.branch.system.cut j)

abbrev generators (q : Jobs.Transport.Query) (s : Result q) := s.2.gens.map (cover q.N)

structure Computes : Prop where
  which : ∀ {α : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}, Input Γ x →
    Num Γ (fun i => bit (Divides (x i)))
  cuts : ∀ {α : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}, Input Γ x →
    ∀ (r : ∀ i, (x i).A.Restriction), (∀ i, (x i).A.findCore = .inr (r i)) →
    Word Γ (fun i => Codec.nat.list.list.list.put (matrices (x i) (r i)))
  lifts : ∀ {α : Type} {Γ : Context α} {x : α → Jobs.Transport.Query}, Input Γ x →
    ∀ (s : ∀ i, Result (x i)), (∀ i, (x i).A.findCore = .inl (s i)) →
    PermList Γ (fun i => generators (x i) (s i))

end Core

end GI.Quartic.Large.Linear.Jobs.VectorRAM

