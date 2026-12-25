module

public import Isomorphism.LogSquared.LocalRAM.RankShape

@[expose] public section

/-! # Both projected answers lie in the current packet -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Linked.Presented.Side

namespace Rank

section
variable {Q A B C : Type} {Reply : Q → Type} (f : ∀ q, Reply q) (script : Q → Script)
    (p : Query Reply A) (q : Query Reply B) (g : A → B → C) (fee : ℕ)

private def pair : Query Reply C :=
  .charge fee (p.bind fun u => .charge fee (q.bind fun v => .done (g u v)))

private theorem pair_log :
    Feedback.events p f script ++ Feedback.events q f script =
      Feedback.events (pair p q g fee) f script := by
  simp only [Feedback.events,pair,Query.requests,Query.requests_bind,List.append_nil,
    List.flatMap_append]

private theorem pair_output :
    (pair p q g fee).run f = g (p.run f) (q.run f) := by
  simp only [pair,Query.run,Query.run_bind]

end

namespace Run

variable {r : ℕ} (x : Run r)

abbrev firstCall (p : x.Packet) :=
  Joined.check x.main x.address x.entry x.station.space x.station.tables x.fee _
    (Joined.first x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
      x.A x.B (x.s.left_aligned x.w) p)

abbrev secondCall (p : x.Packet) :=
  Joined.check x.main x.address x.entry x.station.space x.station.tables x.fee _
    (Joined.second x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
      x.A x.B (x.s.right_aligned x.w) p)

abbrev round := Joined.round x.A x.B x.u x.firstCall x.secondCall x.fee

abbrev L (z : x.Packet) := x.port.output (x.left z)
abbrev V (z : x.Packet) := x.port.output (x.right z)
abbrev rank (z : x.Packet) := x.port.output (x.round z)

theorem round_log (z : x.Packet) :
    x.port.log (x.left z) ++ x.port.log (x.right z) = x.port.log (x.round z) := by
  exact pair_log x.port.f x.port.script (x.left z) (x.right z)
    (fun l v => Iteration.decision x.A x.B x.u (z.turn l v)) x.fee

theorem rank_eq (z : x.Packet) :
    x.rank z = Iteration.decision x.A x.B x.u (z.turn (x.L z) (x.V z)) := by
  exact pair_output x.port.f (x.left z) (x.right z)
    (fun l v => Iteration.decision x.A x.B x.u (z.turn l v)) x.fee

variable (good : ∀ q, Wide.valid q (x.port.f q))
include good

theorem left_valid (z : x.Packet) : values (x.L z) ⊆ z.value.solutions := by
  have eq := Joined.check_exact x.main x.address x.entry x.station.space x.station.tables x.fee _
    (Joined.first x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
      x.A x.B (x.s.left_aligned x.w) z)
    (x.R.firstTrial_exact (x.ord x.main) x.main.factors x.main.outer_estimates (x.s.contains x.w) x.A x.B
      (x.s.left_aligned x.w) (x.s.right_aligned x.w) z) x.port.f (fun q _ => good q)
  exact eq.symm ▸ (fun _ h => h.1)

theorem right_valid (z : x.Packet) : values (x.V z) ⊆ z.value.solutions := by
  have eq := Joined.check_exact x.main x.address x.entry x.station.space x.station.tables x.fee _
    (Joined.second x.main x.address x.entry x.R (x.ord x.main) (x.s.contains x.w)
      x.A x.B (x.s.right_aligned x.w) z)
    (x.R.secondTrial_exact (x.ord x.main) x.main.factors x.main.outer_estimates (x.s.contains x.w) x.A x.B
      (x.s.left_aligned x.w) (x.s.right_aligned x.w) z) x.port.f (fun q _ => good q)
  exact eq.symm ▸ (fun _ h => h.1)

theorem selection (z : x.Packet) :
    QuarticJoined.Choice.decideRanks (x.layout.select [] z.value (x.L z) (x.V z)) =
      x.wire.tagged (x.rank z) := by
  rw [x.rank_eq]
  exact (@QuarticJoined.Layout.select_eq x.layout [] x.u z
    (inferInstance : Finite x.R.Q) (inferInstance : DecidableEq x.R.Q)
    (x.L z) (x.V z) (x.left_valid good z) (x.right_valid good z)).trans
      (x.wire.decide_turn z (x.L z) (x.V z))

end Run

end Rank

end GI.LogSquared.Wide.Wire.Sweep
end
