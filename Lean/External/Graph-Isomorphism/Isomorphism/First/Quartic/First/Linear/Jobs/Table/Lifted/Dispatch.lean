module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Overflow
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Short

@[expose] public section

/-!
# Reducing the full table to the single primitive service

For long blocks the deterministic scan supplies either the complete list or a proof
of strict overflow. Only the latter branch enters the primitive
service. Both branches preserve the exact ordered parent dialogue.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)

abbrev Known {α : Type} (Γ : Context α) (c : α → PrimitiveCase) :=
  Given Γ (fun i => (c i).x) (fun i => (c i).z)

abbrev Live {α : Type} (Γ : Context α) (c : α → PrimitiveCase) :=
  Available Γ (fun i => (c i).x.session) (fun i => (c i).x.session.used (c i).solve)

def Large : Prop :=
  ∀ {α : Type} {Γ : Context α} (c : α → PrimitiveCase), Known Γ c → Live Γ c →
    RunsAt Γ (fun i => (c i).place) (fun i => (c i).solve)

namespace Large

variable (run : Large)
include run

theorem expand {α : Type} {Γ : Context α} (c : α → PrimitiveCase) (known : Known Γ c)
    (live : Ready Γ (fun i => (c i).x.session) (fun i => (c i).z.job)) :
    Executes Γ (fun i => (c i).x.session) (fun i => (c i).z.job) := by
  have sub : Live Γ c := live.restrict _ (by
    intro i w hw
    change w ∈ (c i).z.job.requests (c i).x.f
    rw [(c i).requested]
    exact hw)
  have sent := run c known sub
  let y := fun i => (c i).solve.run (c i).x.f
  have done := Plays.finish sent
    (v := fun i => (c i).x.session.reply ((c i).restore (y i))) (by
      intro β e out
      exact restore (c := fun i => c (e i)) (known.reindex e) (fun i => y (e i)) out)
  apply Plays.congr done
  · exact fun i => congrArg (List.flatMap (c i).x.script) (c i).requested.symm
  · exact fun i => congrArg (c i).x.session.reply (c i).answer.symm

theorem pairs : Pairs := by
  intro α Γ x z data live
  apply Plays.ifTest (Fold.isLess data.degree data.arity)
  · intro β f long
    have info := data.reindex f
    apply Plays.option (z := fun i => (z (f i)).scan) info.overflow
    · intro γ e miss
      exact run.expand (fun i => ⟨x (f (e i)),z (f (e i)),long (e i),miss i⟩)
        (info.reindex e) ((live.reindex f).reindex e)
    intro γ e l hit
    exact (info.reindex e).enumerated (fun i => long (e i)) l hit ((live.reindex f).reindex e)
  intro β e small
  exact (data.reindex e).short (fun i => Nat.le_of_not_gt (small i)) (live.reindex e)

theorem computes : Computes := Stages.computes (Pairs.stages (pairs run))

end Large

end GI.Quartic.TableRAM.Lifted
