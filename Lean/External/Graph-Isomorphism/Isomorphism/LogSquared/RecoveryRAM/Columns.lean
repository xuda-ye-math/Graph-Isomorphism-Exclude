module

public import Isomorphism.LogSquared.RecoveryRAM.Grid

@[expose] public section

/-! # Numbering the ambient action and its induced row action simultaneously -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.RecoveryPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}


open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Ordinary GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open GI.Bound GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.RAM.Quartic
open ProjectedPlay
open GI.RAM.First.Quartic.Inflation.Affine.Induced


namespace Known
variable {b : α → Board} (h : Known Γ b)
include h

theorem permuted :
    PermList Γ (fun i => (b i).N.gens.map (b i).C.outer.toPerm) := by
  let l := fun i => (b i).N.gens
  let n := fun i => (l i).length
  have g := Atom.Probe.entries (l := l) (f := fun i => (b i).act) h.data.perms h.data.degree
  apply Atom.Probe.mapTables (l := l) (fun i => (b i).C.outer.toPerm)
    (Atom.Probe.count (l := l) (f := fun i => (b i).act) h.data.perms)
  exact outer (h.data.liftFin n) (fun z => (b z.1).view)
    (h.last.pull Sigma.fst some (fun _ _ => rfl)) (fun z => (l z.1).get z.2) g

theorem degree : Num Γ (fun i => Fintype.card (b i).P) :=
  h.data.degree.congr fun i => (b i).view.size.symm

theorem generators : PermList Γ (fun i => (b i).T.gens.map (b i).T.action) :=
  Word.congr h.data.perms fun i => Affine.Seed.generators_eq (b i).view (b i).hg

theorem packet (q : ∀ i, (b i).N.VectorPair)
    (hw : Word Γ (fun i => Batch.packed (fun a => Batch.packed ((b i).entry (q i) a)))) :
    Word Γ (fun i => (((b i).table (q i) (h.valid i)).packet (b i).T).encode) := by
  have cols := First.Direct.Extension.paired (fun i => (b i).N.gens) (fun i => (b i).T.action)
    (fun i => (b i).C.outer.toPerm) h.degree h.length h.generators h.permuted
  refine TablesRun.packet_columns (fun i => (b i).T) (fun i => (b i).C.outer)
    (fun i => (b i).C.entries ((b i).grid (q i))) h.degree h.length cols ?_
  apply hw.congr
  intro i
  rw [← Batch.packed_grid]
  apply congrArg Batch.packed
  funext a
  apply congrArg Batch.packed
  funext c
  exact (Affine.Seed.reply_eq (b i).view (b i).hg _).symm

end Known

end GI.LogSquared.Wide.Wire.RecoveryPlay
end
