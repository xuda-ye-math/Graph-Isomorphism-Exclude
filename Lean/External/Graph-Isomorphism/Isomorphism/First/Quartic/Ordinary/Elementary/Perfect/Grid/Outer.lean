module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Project

@[expose] public section

/-!
# Generator columns for the projected table

On an image generator the action on orbit classes is the ambient
action on those classes. This equality follows from normality and
does not require a separate physical choice of a lift.
-/

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

open scoped GI.Quartic.OrdinaryRAM.Timing

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source)

theorem outer_eq (g : u.N.G) :
    u.quotientRows.action.toPerm (u.top.rangeRestrict g) = u.L.action.toPerm g := by
  apply Equiv.ext
  intro i
  rw [RightAction.toPerm_apply,RightAction.toPerm_apply,← map_inv]
  exact u.w.orbitTop_apply u.s.gamma (u.task.orbitProjection u.s.x.F) i g⁻¹

theorem outer_map :
    u.projected.gens.map u.quotientRows.action.toPerm = u.N.gens.map u.L.action.toPerm := by
  change (u.N.gens.map u.top.rangeRestrict).map _ = _
  rw [List.map_map]
  exact List.map_congr_left (fun g _ => u.outer_eq g)

variable (f : u.Answers)

theorem exact_rows (hf : u.clean f u.grid) : u.quotientRows.Exact (u.entries f) :=
  u.task.runOrbitEntries_exact u.s.x.F u.w u.hn u.s.active u.s.q.inside u.support
    u.s.a.S.tables u.s.a.S.models.aut f u.s.a.S.correct u.s.a.S.priced hf

theorem valid_rows (hf : u.clean f u.grid) :
    u.task.orbitValid u.s.x.F u.w u.s.x.exact (u.entries f) = true :=
  u.task.orbitValid_of_exact u.s.x.F u.w u.s.x.exact (u.entries f) (u.exact_rows f hf)

abbrev checked (hf : u.clean f u.grid) :=
  u.task.orbitChecked u.s.x.F u.w u.s.x.exact (u.entries f) (u.valid_rows f hf)

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h


theorem outer_map :
    PermList Γ (fun i => (u i).projected.gens.map (u i).quotientRows.action.toPerm) := by
  let l := fun i => (u i).N.gens
  let g := fun i y => Jobs.cover (u i).N y
  let k := fun i => (l i).length
  have n := Atom.Probe.count (l := l) (f := g) h.seed.perms
  have read := Atom.Probe.entries (l := l) (f := g) h.seed.perms h.seed.degree
  have image := (h.pull (Δ := Γ.bindFin k) Sigma.fst some (fun _ _ => rfl)).outer
    (fun z => (l z.1).get z.2) read
  have out := Atom.Probe.mapTables (l := l) (fun i g => (u i).L.action.toPerm g) n image
  apply Word.congr out
  intro i
  exact congrArg (Codec.permutation _).list.put (u i).outer_map.symm

set_option maxHeartbeats 540000 in
theorem checked_packet (f : ∀ i, (u i).Answers)
    (M : Word Γ (fun i => (u i).gridWord (f i))) (hf : ∀ i, (u i).clean (f i) (u i).grid) :
    Word Γ (fun i => (((u i).checked (f i) (hf i)).packet (u i).projected).encode) := by
  let x := fun i => (u i).checked (f i) (hf i)
  have shown : Word Γ (fun i => (TablePacket.display (u i).projected.action
      (u i).projected.gens (x i)).encode) := by
    refine TablePacket.assemble (fun i => (u i).projected.action)
      (fun i => (u i).projected.gens) x h.basic.degree h.count h.top_gens h.outer_map ?_
    intro β Δ e r he a b ha hb
    dsimp only [x,Source.checked,Elementary.Task.orbitChecked,Linked.checked] at a b ha hb ⊢
    have read := (h.pull (Δ := Δ) e r he).projected_cell (fun i => f (e i))
      (M.pull e r he) a b ha hb
    dsimp only [Source.projectedCell,Source.projected] at read
    exact read
  exact shown.congr (fun _ => rfl)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

