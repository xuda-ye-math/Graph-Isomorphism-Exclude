module

public import Isomorphism.LogSquared.DisplacementRAM.Cell
public import Isomorphism.LogSquared.LocalRAM.TableColumns

@[expose] public section

/-! # Rebuilding the table packet in the numbering of the input -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

namespace Data


variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h


open GI.LogSquared.Wide
variable {q : α → ℕ} (T : ∀ i, Numbered (q i) (u i).m (u i).N.G)
    (ht : ∀ i, (T i).action = (u i).act)
    (hs : ∀ i, (T i).gens = (u i).N.gens)

include ht hs

theorem columns :
    Scan.Batch Γ (fun i => (T i).gens.map
      ((T i).action.prod ((u i).rows main).action.toPerm)) := by
  let l := fun i => (u i).N.gens
  let k := fun i => (l i).length
  have K := Atom.Probe.count (l := l) (f := fun i => (u i).act) h.seed.perms
  have ht' := h.pull (Δ := Γ.bindFin k) Sigma.fst some (fun _ _ => rfl)
  have p := Atom.Probe.entries (l := l) (f := fun i => (u i).act) h.seed.perms h.seed.degree
  have q := Atom.Probe.mapTables (l := l) (fun i => ((u i).rows main).action.toPerm) K
    (ht'.action main (fun z => (l z.1).get z.2) p)
  apply Word.congr (First.Direct.Extension.paired l (fun i => (u i).act)
    (fun i => ((u i).rows main).action.toPerm) h.seed.degree (h.count main) h.seed.perms q)
  intro i
  simp only [hs i,ht i]
  rfl

variable (L : ∀ i, ((u i).orbit main).Index → ((u i).orbit main).Index → (u i).N.Raw)

theorem packet (ok : ∀ i, Equations.accepted ((u i).rows main) (T i) (L i) = true)
    (hw : Word Γ (fun i => GI.RAM.Quartic.Focus.grid (T i)
      (Equations.matrix ((u i).rows main) (T i) (L i)))) :
    Word Γ (fun i => ((Equations.table ((u i).rows main) (T i) (L i) (ok i)).packet (T i)).encode) :=
  TablesRun.packet_columns T (fun i => ((u i).rows main).action)
    (fun i => Equations.matrix ((u i).rows main) (T i) (L i))
    h.seed.degree (h.count main) (h.columns main T ht hs) hw

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
