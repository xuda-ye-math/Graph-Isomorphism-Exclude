module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Join.Translate

@[expose] public section

/-!
# Recording the translated answers in eligible-list order
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover
open GI.Position GI.Faithful GI.RAM.ShortRead

open GI.FiniteAlgebra.Transport

variable {α : Type} {Γ : Formula.Context α} {u : α → Hit}

theorem placeOne (op : UnitRAM.Serves) (budget : Budget) (h : Ready Γ u)
    (tasks : Archive.Visible Γ (fun i => (u i).b.taskWord) (fun i => (u i).b.taskList))
    (ans : Archive.Records Γ id (fun i => (u i).responses))
    (g : ∀ i, (u i).b.eligible)
    (hg : Scan.Table Γ (fun i => (u i).b.perm (g i))) :
    Archive.Visible Γ (fun i => Pullback.coset (u i).b.x.amb)
      (fun i => occupants (u i) (g i)) := by
  have solved := common (u := u) budget h.surface tasks ans g hg
  let v := h.surface.visible
  let j := fun i => (u i).b.i
  have asc := v.exposed.ascendActual (fun i => (u i).b.roll) j
    (v.colors.retained j h.surface.shown)
  have ambient := asc.reply (fun i => found (u i) (g i)) solved
  have tr := Ready.translation (u := u) h op
  have value : Scan.Table Γ (fun i => (u i).b.x.amb (basis (u i) (g i))) :=
    Word.congr (hg.mul tr v.total) fun i =>
      congrArg (Codec.permutation _).put (map_mul (u i).b.x.amb _ _).symm
  exact placedWord (fun i => place (u i)) (fun i => (u i).b.x.amb)
    (fun i => basis (u i) (g i)) (fun i => found (u i) (g i)) v.total ambient value

theorem placeMany (op : UnitRAM.Serves) (budget : Budget) (h : Ready Γ u)
    (ans : Archive.Records Γ id (fun i => (u i).responses)) :
    Archive.Visible Γ (fun i => Pullback.coset (u i).b.x.amb)
      (fun i => candidates (u i)) := by
  have S : Surface Γ (fun i => (u i).b) := h.surface
  have gs := S.eligible op h.faithful
  have count := Atom.Probe.count (l := fun i => (u i).b.gs) (f := fun i => (u i).b.perm) gs
  have list := Atom.Probe.entries (l := fun i => (u i).b.gs) (f := fun i => (u i).b.perm)
    gs S.visible.total
  have tasks := @Archive.Visible.liftFin α Γ (fun i => (u i).b.taskType)
    (fun i => (u i).b.taskWord) (fun i => (u i).b.taskList) (budget.jobs S gs)
    (fun i => (u i).b.gs.length)
  have rows := placeOne (α := Σ i, Fin (u i).b.gs.length)
    (Γ := Γ.bindFin fun i => (u i).b.gs.length) (u := fun z => u z.1)
    op budget (h.liftFin fun i => (u i).b.gs.length) tasks (ans.liftFin fun i => (u i).b.gs.length)
    (fun z => (u z.1).b.gs.get z.2) list
  exact @Archive.flatMap α Γ (fun i => (u i).b.eligible)
    (fun i => GeneratorCoset (u i).b.x.N.A.ambient) (fun i => Pullback.coset (u i).b.x.amb)
    (fun i => (u i).b.gs) (fun i => occupants (u i)) count rows

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut.Join
