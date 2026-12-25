module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Padding

@[expose] public section

/-!
# Executing the lifted table program

All calls on an overflowing image now have their original output
and ordered dialogue. The earlier decomposition therefore yields
a solver for every visible table, using the true degree and its
scale as the only numeric parameters supplied outside the packet.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Tables.Fixed
open Primitive.Labelled.Subsets (Place Permit RunsAt)


theorem Cover.begin {α : Type} {Γ : Context α}
    {z : α → Cover.Ground} {n : α → ℕ}
    (τ : ∀ i, RightAction (z i).H (Fin (n i))) (v : ∀ i, Cells (z i).H (n i))
    (hv : ∀ i, SmallCells (z i).s (v i))
    (p : ∀ i, (z i).Path)
    (hb : ∀ i, (Node.bot (z i).y.x).group.comap (z i).D.project ≤ (τ i).toPerm.ker)
    (h : Cover.Seen Γ (fun i => ⟨z i,n i,τ i,v i,hv i⟩))
    (hs : Word Γ (fun i => First.Quartic.series (p i)))
    (port : Permit Γ (fun i => (z i).place)
      (fun i => (z i).chain (p i) (τ i) (hb i) (v i))) :
    RunsAt Γ (fun i => (z i).place) (fun i => (z i).chain (p i) (τ i) (hb i) (v i)) :=
  h.chain p hb hs port

theorem Known.task {α : Type} {Γ : Context α} {c : α → PrimitiveCase}
    (k : Known Γ c) (live : Live Γ c) :
    RunsAt Γ (fun i => (c i).ground.place) (fun i => (c i).task) := by
  exact Cover.begin (z := fun i => (c i).install
    (Row.Enumeration.prepare (Row.seed 0) (c i).x.hd (c i).aut (c i).image) (c i).built)
    (n := fun i => (c i).block.b)
    (fun i => (c i).block.action) (fun i => (c i).cell) (fun i => (c i).initial.small)
    (fun i => (c i).path) (fun i => (c i).block.fixed (c i).scope)
    k.seen k.series live.portion

theorem large : Large := by
  intro α Γ c k live
  exact Plays.congr (k.task live) (fun i => (c i).visible.symm) (fun i => (c i).output.symm)

theorem computes : Computes := Large.computes large


end GI.Quartic.TableRAM.Lifted
