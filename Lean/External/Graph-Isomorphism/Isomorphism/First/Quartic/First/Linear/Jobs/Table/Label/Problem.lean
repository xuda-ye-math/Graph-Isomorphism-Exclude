module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Plain
public import Isomorphism.First.Caller.Active.Interface

@[expose] public section

/-!
# The data consumed by an active restriction

The child numbering, labels, parent map and active bits are physical
data. A bound on the allowance is supplied for bounded searches. Its
precise value need not be the semantic budget used to certify the
restriction. The local port accepts only ordinary wreath calls.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (modeCode)
open GI.Graph.FirstPlans.Frame.Layers.Active (runtimeWidth)

structure Problem where
  x : Session
  hd : 1 ≤ x.d
  H : Type
  [group : Group H]
  S : Scope x.R H
  n : ℕ
  m : ℕ
  k : ℕ
  u : ℕ
  ρ : RightAction H (Fin n)
  σ : RightAction H (Fin m)
  τ : RightAction H (Fin k)
  P : Layer ρ σ
  i : Fin k
  A : Finset (Fin n)
  z : Label.Restriction τ i P A x.d u
  c : Cells H k
  B : ℕ
  area : Label.allowance m u ≤ B
  small : SmallCells x.s c

attribute [instance] Problem.group

namespace Problem

variable (p : Problem)

abbrev mode := modeCode p.z.mode
abbrev width := runtimeWidth p.z.mode
abbrev base := p.S.base
abbrev worker := p.z.solve p.S p.x.r p.x.t p.hd p.c
abbrev log := p.x.visible p.worker
abbrev reply := Pullback.reply p.base.action (p.worker.run p.x.f)
abbrev active := p.x.used p.worker

end Problem

variable {α β : Type} {Γ : Context α} {p : α → Problem}

structure Known (Γ : Context α) (p : α → Problem) : Prop where
  degree : Num Γ (fun i => (p i).x.d)
  size : Num Γ (fun i => (p i).x.s)
  n : Num Γ (fun i => (p i).n)
  m : Num Γ (fun i => (p i).m)
  k : Num Γ (fun i => (p i).k)
  start : Num Γ (fun i => (p i).i.val)
  mode : Num Γ (fun i => (p i).mode)
  width : Num Γ (fun i => (p i).width)
  cap : Num Γ (fun i => (p i).B)
  parent : Word Γ (fun i => (Codec.nat.vector (p i).n).put (fun j => ((p i).P.parent j).val))
  mask : Word Γ (fun i => List.ofFn fun j => decide (j ∈ (p i).A))
  points : Scan.Batch Γ (fun i => (p i).base.gens.map
    ((p i).base.action.prod (p i).ρ.toPerm))
  motion : Scan.Batch Γ (fun i => (p i).base.gens.map
    ((p i).base.action.prod (p i).τ.toPerm))
  cell : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
    ∀ a b : ∀ j, Fin (p (e j)).k, Num Δ (fun j => (a j).val) → Num Δ (fun j => (b j).val) →
      Word Δ (fun j => Pullback.reply (p (e j)).base.action ((p (e j)).c (a j) (b j)))

abbrev Live (Γ : Context α) (p : α → Problem) :=
  SessionPort.Plain Γ (fun i => (p i).x) (fun i => (p i).active)

abbrev Runs (Γ : Context α) (p : α → Problem) :=
  Plays Γ (fun i => (p i).log) (fun i => (p i).reply)

def Solver : Prop :=
  ∀ {α : Type} {Γ : Context α} (p : α → Problem), Known Γ p → Live Γ p → Runs Γ p

end GI.Quartic.TableRAM.Primitive.Labelled

