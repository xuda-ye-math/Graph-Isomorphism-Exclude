module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Ordinary.Key
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Panels.Return

@[expose] public section

/-!
# Choosing the relation list for an ordinary chart

The original owner column already indexes the ordinary frame. The
ordinary cut uses the invisible kernel on a cheap chart and the
residual subgroup on a selected chart. This choice is made on the
packet by the same test that selects a heavy row.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.LogSquared.CoreRAM.Clock machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

theorem Setting.action (x : Setting) : (x.X.cover : x.H →* Perm x.n) = x.H.subtype :=
  x.geometry.action

theorem Setting.reply_eq (x : Setting) (z : Option (GeneratorCoset x.H)) :
    reply x.X.cover z = reply x.H.subtype z :=
  congrArg (fun f : x.H →* Perm x.n => reply f z) x.action

namespace Given

variable {α β : Type} {Γ : Context α} {x : α → Setting} (h : Given Γ x)
include h

theorem cover : PermList Γ (fun i => (x i).B.map (x i).H.subtype) := by
  apply Word.congr h.data.columns.full
  intro i
  dsimp only
  rw [← (x i).action]
  rfl

theorem top : PermList Γ (fun i => (x i).B.map ((x i).Q.subtype.comp (x i).C.top)) :=
  h.data.columns.tops

theorem roots : PermList Γ (fun i => (x i).C.roots.map (x i).H.subtype) := by
  apply Word.congr h.data.roots
  intro i
  dsimp only
  rw [← (x i).action]
  rfl

theorem invisible : PermList Γ (fun i => (x i).C.invisible.map (x i).H.subtype) := by
  apply Word.congr h.data.invisible
  intro i
  dsimp only
  rw [← (x i).action]
  rfl

theorem residual (hs : ∀ i, (x i).C.selected = true) :
    PermList Γ (fun i => (x i).C.residual.map (x i).H.subtype) := by
  apply Word.congr (h.control hs).residual
  intro i
  dsimp only
  rw [← (x i).action]
  rfl

theorem relations : PermList Γ (fun i => (x i).C.relations.map (x i).H.subtype) := by
  apply cases_word h.selected
  · apply Word.congr ((h.reindex (@Subtype.val α (fun i => (x i).C.selected = true))).residual (fun i => i.property))
    intro i
    dsimp only
    rw [Cover.Chart.relations,ite_eq_left i.property]
  · apply Word.congr (h.reindex (@Subtype.val α (fun i => ¬ (x i).C.selected = true))).invisible
    intro i
    dsimp only
    rw [Cover.Chart.relations,ite_eq_right i.property]

theorem packed (z : ∀ i, Option (GeneratorCoset (x i).H))
    (hz : Word Γ (fun i => reply (x i).H.subtype (z i))) :
    Word Γ (fun i => reply (x i).H.subtype ((x i).C.packed (z i))) := by
  let _ : ∀ i, DecidableEq (x i).X.H := fun i => inferInstanceAs (DecidableEq (x i).H)
  have hq : Word Γ (fun i => reply (x i).X.cover (z i)) :=
    hz.congr (fun i => ((x i).reply_eq (z i)).symm)
  exact (h.data.packed z hq).congr (fun i => (x i).reply_eq ((x i).C.packed (z i)))

end Given
end GI.Quartic.Large.Linear.Jobs.ChartRAM

