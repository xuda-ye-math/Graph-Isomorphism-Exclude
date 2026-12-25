module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import GITheory.Bound.Enumeration.Scale
public import GITheory.Bound.Quartic.Scale
public import Isomorphism.First.Quartic.Ordinary.Layers.Data
public import Isomorphism.First.Quartic.First.Linear.Jobs.Affine

@[expose] public section

/-!
# The interface of a single affine return

Both the chronological reply tape and the pending questions refer to
the actual service calls. An arbitrary suffix follows the replies once
the local plan is complete. This makes successive sections composable
without computing a local trace length in advance.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Inflated GI.Faithful.Layer
open GI.Faithful.Ordinary GI.Faithful.Ordinary.Elementary
open GI.Quartic.Large.Linear
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {k b : ℕ}

abbrev Job (x : Input) (k : ℕ) := Elementary.Call x.F x.hd k

abbrev Answers (x : Input) (k : ℕ) := Elementary.Call.Answers x.F x.hd k

def tape (x : Input) (f : Answers x k) (l : List (Job x k)) :=
  l.flatMap fun q => Driver.frame ((Jobs.affinePacket x.m q).reply (f q))

def questions (x : Input) (l : List (Job x k)) : List (Bits × Bits) :=
  l.map fun q => ((Jobs.affinePacket x.m q).input,[])

def Good (x : Input) (f : Answers x k) (l : List (Job x k)) :=
  ∀ q ∈ l, q.Good (f q)

structure Site where
  x : Input
  B : Slice (x.j.single x.hd).J
  U : Slice (x.j.single x.hd).J
  [vector : B.VectorLayer U]
  inside : U.group ≤ x.F.kernel
  e : Elementary.Entry B U

attribute [instance] Site.vector

variable {α : Type}

structure Visible (Γ : Formula.Context α) (v : α → Site) : Prop where
  data : Given Γ (fun i => (v i).x)
  scale : Num Γ (fun i => (Scales.mk (v i).x.d).W)
  work : Num Γ (fun i => Timing.work (v i).x.d)
  topDegree : Num Γ (fun i => (v i).x.F.degree)
  top : First.Image.PermList Γ (fun i =>
    (v i).x.j.cover.generators.map (v i).x.F.top)
  size : Num Γ (fun i => ((v i).x.j.single (v i).x.hd).measure)
  lower : Word Γ (fun i => (v i).B.generatorBits)
  upper : Word Γ (fun i => (v i).U.generatorBits)
  pair : Word Γ (fun i => ((v i).x.j.single (v i).x.hd).pairBits (v i).e.pair)
  job : Word Γ (fun i =>
    First.Quartic.Inflation.Affine.packet (Jobs.cover (v i).e.frame) (v i).e.job)

abbrev Solver (k : ℕ) := ∀ d, 5 ≤ d → AffineSolver d k

abbrev Priced (A : Solver k) (b : ℕ) := ∀ d hd, (A d hd).Priced b

namespace Site

variable (v : Site)

def leaf (q : Vector.Affine.Large.Leaf v.e.frame k (v.x.j.single v.x.hd).measure) :
    Elementary.Call.Tree v.x.F v.x.hd k q.Reply :=
  Query.reindex (Reply := Elementary.Call.Reply)
    (Elementary.Call.mk v.B v.U v.inside) (Task.route v.x.F v.x.ht ⟨v.e,q⟩)

def plan (A : Solver k) (ha : Priced A b) : Elementary.Call.Tree v.x.F v.x.hd k v.e.frame.Clipped :=
  (v.e.plan (A v.x.d v.x.hd) (ha v.x.d v.x.hd)).tree.substitute v.leaf

def result (A : Solver k) (ha : Priced A b) (f : Answers v.x k) :=
  Jobs.vectorReply v.e.frame (((v.plan A ha).run f).data)

end Site

def Build (A : Solver k) (ha : Priced A b) : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (v : α → Site)
    (f : ∀ i, Answers (v i).x k) (pre rem : ∀ i, List (Job (v i).x k))
    (tail : α → Bits), Visible Γ v →
    (∀ i, Good (v i).x (f i) (((v i).plan A ha).requests (f i))) →
    (∀ i, pre i ++ rem i = ((v i).plan A ha).requests (f i)) →
    (∀ i, rem i ≠ [] → tail i = []) →
    Word Γ (fun i => tape (v i).x (f i) (pre i) ++ tail i) →
    Word Γ (fun i => event (Driver.frame ((v i).result A ha (f i)) ++ tail i)
      (questions (v i).x (rem i)))

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine
