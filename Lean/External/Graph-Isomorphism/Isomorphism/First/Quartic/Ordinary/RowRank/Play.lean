module

public import Isomorphism.First.Quartic.Ordinary.RowRank.Meaning

@[expose] public section

/-!
# Executing a rank test

The first script is followed by the second with the same input packet.
The decision consumes both answer words after the last exchange.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Case r}
    (h : Rows.Measured Γ (fun i => (x i).row))
    (z : ∀ i, (x i).Packet)
    (hz : Word Γ (fun i => (x i).packet (z i)))
include h

variable {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (ports : Ports Γ (fun i => (x i).port) T)
include hz ports

omit h hz ports in
theorem select_word {L : α → QuarticJoined.Layout}
    (H : QuarticJoined.Layout.Display Γ L (fun _ => []))
    (u : ∀ i, (L i).Coset) (a b : ∀ i, (L i).Reply)
    (hu : Word Γ (fun i => QuarticJoined.present (L i).M (u i)))
    (ha : Word Γ (fun i => QuarticJoined.reply (L i).M (a i)))
    (hb : Word Γ (fun i => QuarticJoined.reply (L i).M (b i))) :
    Word Γ (fun i => QuarticJoined.Choice.decideRanks
      ((L i).select [] (u i) (a i) (b i))) :=
  QuarticJoined.Choice.decideRanks_word
    (H.both (z := u) (a := a) (b := b) hu ha hb)

theorem rank_word
    (hl : Word Γ (fun i => QuarticJoined.reply (x i).target ((x i).L (z i))))
    (hr : Word Γ (fun i => QuarticJoined.reply (x i).target ((x i).V (z i)))) :
    Word Γ (fun i => (x i).wire.tagged ((x i).rank (z i))) := by
  have select := select_word (layout (x := x) h) (fun i => (z i).value)
    (fun i => (x i).L (z i)) (fun i => (x i).V (z i)) hz hl hr
  exact select.congr fun i =>
    (x i).selection (ports.correct i) (ports.priced i) (ports.good i) (z i)

omit h hz ports in
theorem tandem {a b : α → Script} {u v w : α → Bits}
    (f : Plays Γ a u) (g : Plays Γ b v)
    (join : ∀ {β : Type} (e : β → α),
      Word (Γ.reindex e) (fun i => u (e i)) → Word (Γ.reindex e) (fun i => v (e i)) →
        Word (Γ.reindex e) (fun i => w (e i))) :
    Plays Γ (fun i => a i ++ b i) w := by
  refine f.bind (r := b) ?_
  intro β e hu
  exact (g.reindex e).finish fun k hv => join (e ∘ k) (hu.reindex k) hv

theorem round :
    Plays Γ (fun i => (x i).port.log ((x i).round (z i)))
      (fun i => (x i).wire.tagged ((x i).rank (z i))) := by
  have out := tandem (w := fun i => (x i).wire.tagged ((x i).rank (z i)))
    (first (x := x) h z hz ports) (second (x := x) h z hz ports)
    (fun e hl hr => rank_word (x := fun i => x (e i)) (h.reindex e)
      (fun i => z (e i)) (hz.reindex e) (ports.reindex e) hl hr)
  exact out.congr (fun i => (x i).round_log (z i)) (fun _ => rfl)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial
