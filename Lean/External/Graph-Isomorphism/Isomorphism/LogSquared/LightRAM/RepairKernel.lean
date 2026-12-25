module

public import Isomorphism.LogSquared.LightRAM.RepairCandidates

@[expose] public section

/-!
# The small-support kernel on the supplied relaxed subgroup

Pointwise fixing uses the original anchors. The derived series takes
one step per unit of the square of the point degree, even though
each permutation also has a prefix acting on the slots.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair

open Formula Image GI.Faithful GI.RAM.ShortRead GI.RAM.Quartic
open GI.FiniteAlgebra (Coordinates)
open GI.FiniteAlgebra.Transport Module
open GI.Position GI.Position.Batches GI.Position.Equalizer
open EqualizerRAM Elimination

namespace Patch

variable (t : Patch)

abbrev subsets := candidates t.xs t.x.B.t

abbrev inside (I : Finset t.x.N.X) :=
  insideList t.xs t.D.action t.D.anchor t.s t.ps I

abbrev lastStep (I : Finset t.x.N.X) := terminalList t.D.action (t.inside I) t.ps

abbrev pieces := allLists t.xs t.x.B.t t.D.action t.D.anchor t.s t.ps

end Patch

variable {aux : GI.RAM.Auxiliary.SingleExponential.Solver} {α β : Type} {Γ : Formula.Context α} {t : α → Patch}

namespace Data

variable (h : Data aux Γ t)
include h

theorem inside (I : ∀ i, Finset (t i).x.N.X)
    (hI : Cover.Shown Γ (fun i => Cover.board (t i).x.x) I) :
    PermList Γ (fun i => ((t i).inside (I i)).map (t i).u) := by
  have a := Prime.outside (a := fun i => (t i).x.x) (B := I) h.visible.exposed hI
  have w := Atom.Pointwise.fastPointwise (Γ := Γ) (fun i => (t i).view)
    (fun i => (t i).s) (fun i => (t i).x.basePoints (I i)) (fun i => (t i).ps)
    h.width (h.project.list _ h.gens) a h.visible.points
  exact h.extend.list (fun i => (t i).inside (I i)) w

theorem terminal (l : ∀ i, List (t i).S) (hl : PermList Γ (fun i => (l i).map (t i).u)) :
    PermList Γ (fun i => (terminalList (t i).D.action (l i) (t i).ps).map (t i).u) := by
  let f := fun i => (t i).u.comp (listGroup (l i)).subtype
  have g : PermList Γ (fun i => (internal (l i)).map (f i)) :=
    Word.congr hl fun i => congrArg (Codec.permutation _).list.put
      (SelectionRAM.internal_numbered (t i).u (l i)).symm
  have p := SelectionRAM.derived
    (fun i => (t i).D.action.comap (listGroup (l i)).subtype) (fun i => (t i).ps) f
    (fun i => restricted_faithful _ _ (t i).D.injective) (fun i => (t i).D.complete)
    (fun i => (t i).faithful.comp (listGroup (l i)).subtype_injective)
    h.degree h.card (fun i => internal (l i)) g _ (h.card.mul h.card)
  apply Word.congr p
  intro i
  dsimp only
  rw [terminalList,List.map_map]
  rfl

theorem pieces : PermList Γ (fun i => (t i).pieces.map (t i).u) := by
  let l := fun i => (t i).subsets
  have d := h.liftFin (fun i => (l i).length)
  have g := d.inside (fun z => (l z.1).get z.2) (Archive.Visible.entries h.candidates)
  have w := d.terminal (fun z => (t z.1).inside ((l z.1).get z.2)) g
  apply Word.congr (Atom.Probe.collect (l := l)
    (fun i I => ((t i).lastStep I).map (t i).u) (Archive.Visible.count h.candidates) w)
  intro i
  dsimp only
  rw [Patch.pieces,allLists,List.map_flatMap]

theorem kernel : PermList Γ (fun i => (t i).ks.map (t i).u) :=
  SelectionRAM.compact (fun i => (t i).D.action) (fun i => (t i).ps) (fun i => (t i).u)
    (fun i => (t i).D.injective) (fun i => (t i).D.complete) (fun i => (t i).faithful)
    h.degree (fun i => (t i).pieces) h.pieces

end Data
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM.Repair
