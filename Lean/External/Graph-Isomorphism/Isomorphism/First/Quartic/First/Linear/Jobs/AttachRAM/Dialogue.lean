module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Stages
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Matches
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.DiagonalTest
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Switch

@[expose] public section

/-!
# Reading the split dialogue through its two optional stages

An empty answer after matching or after the ordinary test skips
all remaining stages. On a live branch, the exact returned coset
determines the next visible question.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Selected

variable (u : Selected)

abbrev next (p : Option u.Pair) : u.Program :=
  Split.next u.x.C.residual u.x.B u.x.H.subtype u.x.H.subtype_injective p

namespace Running

variable {α β : Type} {Γ : Formula.Context α} {u : α → Selected} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (h : Running Γ u T)

include h

variable (s : ∀ i, (u i).Schedule)

theorem finish (z : ∀ i, Option (u i).Pair)
    (hz : Word Γ (fun i => reply (u i).double.square (z i))) :
    Plays Γ (fun i => (s i).log (GI.Abelian.Preliminary.close (z i)))
      (fun i => (u i).output (GI.Abelian.Preliminary.close (z i))) := by
  apply Replies.switch (fun i => (u i).double.square) z hz
    (fun i p => (s i).log (GI.Abelian.Preliminary.close p))
    (fun i p => (u i).output (GI.Abelian.Preliminary.close p))
    (fun _ => ⟨rfl,rfl⟩)
  intro β e p hp
  have hh := h.reindex e
  have hc := hh.centers (fun i => s (e i)) p hp
  refine Plays.congr (Plays.finish hc ?_) (fun _ => (List.append_nil _).symm) (fun _ => rfl)
  intro γ f recv
  exact Replies.exit (fun i => (u (e (f i))).x.H.subtype)
    (hh.reindex f).given.data.degree (fun i => (u (e (f i))).value (.centers (p (f i)))) recv

theorem ordinaryStep (p : ∀ i, (u i).Pair)
    (hp : Word Γ (fun i => coset (u i).double.square (p i))) :
    Plays Γ (fun i => (s i).log ((u i).next (some (p i))))
      (fun i => (u i).output ((u i).next (some (p i)))) := by
  let z := fun i => (u i).double.diagonal (p i)
  have hq := h.ordinary s z (h.doubled.diagonalLeft p) (h.doubled.diagonalRight p hp)
  let a := fun i => (u i).value (.ordinary (z i))
  let b := fun i => (u i).double.filter (p i) (a i)
  apply Plays.bind hq (r := fun i => (s i).log (GI.Abelian.Preliminary.close (b i)))
  intro β e recv
  have hh := h.reindex e
  have hf := hh.doubled.filter (fun i => p (e i)) (hp.reindex e) (fun i => a (e i)) recv
  exact hh.finish (fun i => s (e i)) (fun i => b (e i)) hf

theorem afterMatch (a : ∀ i, (u i).Result)
    (ha : Word Γ (fun i => reply (u i).x.H.subtype (a i))) :
    Plays Γ (fun i => (s i).log ((u i).next ((u i).double.matched (a i))))
      (fun i => (u i).output ((u i).next ((u i).double.matched (a i)))) := by
  apply Replies.switch (fun i => (u i).double.square)
    (fun i => (u i).double.matched (a i)) (h.doubled.matched a ha)
    (fun i p => (s i).log ((u i).next p))
    (fun i p => (u i).output ((u i).next p)) (fun _ => ⟨rfl,rfl⟩)
  intro β e p hp
  exact (h.reindex e).ordinaryStep (fun i => s (e i)) p hp

theorem play : Plays Γ (fun i => (s i).script)
    (fun i => (u i).output (u i).transcript) := by
  let r := fun i => (u i).value (.matching (u i).beginTest)
  let q := fun i => (u i).next ((u i).double.matched (r i))
  apply Plays.bind (h.matching s) (r := fun i => (s i).log (q i))
  intro β e recv
  exact (h.reindex e).afterMatch (fun i => s (e i)) (fun i => r (e i)) recv

theorem run : Plays Γ (fun i => (s i).script)
    (fun i => reply (u i).x.H.subtype ((u i).y.answer (u i).y.program)) := by
  apply Plays.finish (h.play s)
  intro β e recv
  apply ((h.given.reindex e).packed (fun i => (u (e i)).raw (u (e i)).transcript) recv).congr
  intro i
  exact congrArg (reply (u (e i)).x.H.subtype) (u (e i)).run_eq.symm

end Running

end Selected

end GI.Quartic.Large.Linear.Jobs.AttachRAM
