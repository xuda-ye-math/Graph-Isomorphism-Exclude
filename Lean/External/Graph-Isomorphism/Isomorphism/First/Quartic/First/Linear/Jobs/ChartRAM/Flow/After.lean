module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Stages
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Switch

@[expose] public section

/-!
# The final two tests of a selected chart

The ordinary return can rule out the candidate before the center
stage. Otherwise the paired response is projected to the first side.
Both decisions are made from words computed after the previous test.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

namespace Running

variable {α β : Type} {Γ : Context α} {y : α → Site} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (h : Running Γ y T)
include h

variable (s : ∀ i, (y i).Schedule)

variable (hs : ∀ i, (y i).x.C.selected = true)
include hs

theorem close (z : ∀ i, Option (y i).Pair)
    (hz : Word Γ (fun i => reply (Wreath.square (y i).x.H.subtype) (z i))) :
    Plays Γ (fun i => (s i).log (GI.Abelian.Preliminary.close (z i)))
      (fun i => (y i).output (GI.Abelian.Preliminary.close (z i))) := by
  apply Replies.switch (fun i => Wreath.square (y i).x.H.subtype) z hz
    (fun i p => (s i).log (GI.Abelian.Preliminary.close p))
    (fun i p => (y i).output (GI.Abelian.Preliminary.close p))
    (fun _ => ⟨rfl,rfl⟩)
  intro β e p hp
  have hh := h.reindex e
  have hc := hh.centers (fun i => s (e i)) (fun i => hs (e i)) p hp
  refine Plays.congr (Plays.finish hc ?_) (fun _ => (List.append_nil _).symm)
    (fun _ => rfl)
  intro γ f recv
  exact Replies.exit (fun i => (y (e (f i))).x.H.subtype)
    ((hh.reindex f).given.data.degree) (fun i => (y (e (f i))).value (.centers (p (f i)))) recv

theorem next (b : ∀ i, GeneratorCoset (y i).x.H)
    (hb : Word Γ (fun i => coset (y i).x.H.subtype (b i))) :
    Plays Γ (fun i => (s i).log ((y i).x.linked.next (y i).x.left (some (b i))))
      (fun i => (y i).output ((y i).x.linked.next (y i).x.left (some (b i)))) := by
  let z := fun i => (y i).x.compare (b i)
  have hw := h.ordinary s z (h.given.compare_left hs b) (h.given.compare_right hs b hb)
  let a := fun i => (y i).value (.ordinary (z i))
  let p := fun i => (y i).x.finish (b i) (a i)
  apply Plays.bind hw (r := fun i => (s i).log (GI.Abelian.Preliminary.close (p i)))
  intro β e recv
  have hh := h.reindex e
  have hp := hh.given.finish (fun i => hs (e i)) (fun i => b (e i))
    (hb.reindex e) (fun i => a (e i)) recv
  exact hh.close (fun i => s (e i)) (fun i => hs (e i)) (fun i => p (e i)) hp

theorem afterMatching (r : ∀ i, (y i).Result)
    (hr : Word Γ (fun i => reply (y i).x.H.subtype (r i))) :
    Plays Γ (fun i => (s i).log ((y i).x.linked.next (y i).x.left ((y i).x.candidate (r i))))
      (fun i => (y i).output ((y i).x.linked.next (y i).x.left ((y i).x.candidate (r i)))) := by
  apply Replies.switch (fun i => (y i).x.H.subtype) _ (h.given.candidate r hr hs)
    (fun i p => (s i).log ((y i).x.linked.next (y i).x.left p))
    (fun i p => (y i).output ((y i).x.linked.next (y i).x.left p)) (fun _ => ⟨rfl,rfl⟩)
  intro β e b hb
  exact (h.reindex e).next (fun i => s (e i)) (fun i => hs (e i)) b hb

end Running
end GI.Quartic.Large.Linear.Jobs.ChartRAM
