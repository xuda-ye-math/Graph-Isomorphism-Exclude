module

public import Isomorphism.SingleExponential.Ordinary.Timing
public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Computes
public import Isomorphism.First.Quartic.First.Linear.Jobs.Response
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply

@[expose] public section

/-!
# A direct table call on an available action
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open Layers


/-- One answering environment shared by all stages of an equation. -/
structure Port where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  F : Frame j
  c : Rules
  r : Tables.Rates
  T : Tables.Reduction r d
  f : ∀ z : F.Request c, z.val.Reply
  header : Bits

namespace Port

variable (s : Port)

abbrev Program (X : Type) := Query (fun z : s.F.Request s.c => z.val.Reply) X
abbrev message (z : s.F.Request s.c) := (s.header ++ z.val.encode,z.val.wireReply (s.f z))
abbrev trace {X : Type} (A : s.Program X) : Script := (A.requests s.f).map s.message
abbrev valid {X : Type} (A : s.Program X) : Prop :=
  ∀ z ∈ A.requests s.f, z.val.Good (s.f z)

def call {n : ℕ} {G : Type} [Group G] {R : Numbered s.d n G}
    {t : Tables.Input G} (h : Table.Limits s.F s.c s.r R t) : TableRAM.Call where
  d := s.d
  s := n
  G := G
  R := R
  t := t
  r := s.r
  T := s.T
  j := s.j
  F := s.F
  c := s.c
  mode := .direct
  support := h
  f := s.f
  header := s.header

end Port

variable {α : Type} {Γ : Formula.Context α}
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}

structure Ready (Γ : Formula.Context α) (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (s : α → Port) : Prop where
  degree : Num Γ (fun i => (s i).d)
  scale : Num Γ (fun i => Timing.work (s i).d)
  header : Word Γ (fun i => (s i).header)
  rate : ∀ i, (s i).r = r
  actual : ∀ i, HEq (s i).T (T (s i).d (s i).hd)
  source : ∃ n : α → ℕ, Num Γ n ∧ ∀ i, (s i).j.measure ≤ n i

namespace Ready

variable {s : α → Port} (h : Ready Γ T s)

include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (a : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (a i) z = Γ.val i (e z)) :
    Ready Δ T (fun i => s (e i)) :=
  ⟨h.degree.pull e a he,h.scale.pull e a he,h.header.pull e a he,
    fun i => h.rate (e i),fun i => h.actual (e i),by
      obtain ⟨n,hn,bound⟩ := h.source
      exact ⟨fun i => n (e i),hn.pull e a he,fun i => bound (e i)⟩⟩

theorem reindex {β : Type} (e : β → α) : Ready (Γ.reindex e) T (fun i => s (e i)) :=
  h.pull e id (fun _ _ => rfl)

theorem table (good : TableRAM.EnumerationComputes T Timing.work)
    {n : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (s i).d (n i) (G i)} {t : ∀ i, Tables.Input (G i)}
    (L : ∀ i, Table.Limits (s i).F (s i).c (s i).r (R i) (t i))
    (data : Word Γ (fun i => ((t i).packet (R i)).encode))
    (valid : ∀ i, (s i).valid (Table.run (s i).T (L i))) :
    Plays Γ (fun i => (s i).trace (Table.run (s i).T (L i)))
      (fun i => Jobs.response (R i).action ((Table.run (s i).T (L i)).run (s i).f)) :=
  good.direct (fun i => (s i).call (L i)) (fun i => (s i).hd) h.rate h.actual h.degree
    h.scale data valid h.header (fun _ => rfl)

end Ready

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.External
