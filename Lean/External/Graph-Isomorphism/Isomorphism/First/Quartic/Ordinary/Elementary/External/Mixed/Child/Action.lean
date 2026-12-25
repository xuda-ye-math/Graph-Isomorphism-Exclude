module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Data
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Encode
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Cut.Projected

@[expose] public section

/-!
# Recovering the restricted action on the ordered cyclic basis
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover

open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {b : α → Batch}

namespace Surface

variable (h : Surface Γ b)
include h


theorem included (g : ∀ i, ((b i).x.N.A.shrink (b i).I).ambient)
    (hg : Scan.Table Γ (fun i => (b i).x.childAmb (b i).i (g i))) :
    Scan.Table Γ (fun i => (b i).x.amb ((b i).x.N.A.included (b i).I (g i))) :=
  (h.visible.exposed.ascend (fun i => (b i).roll) (fun i => (b i).i)
    (h.visible.colors.retained (fun i => (b i).i) h.shown)).table g hg

theorem parentColumns (g : ∀ i, ((b i).x.N.A.shrink (b i).I).ambient)
    (hg : Scan.Table Γ (fun i => (b i).x.childAmb (b i).i (g i))) :
    Word (Γ.bindFin fun i => (b i).k) (fun z =>
      (b z.1).x.row ((b z.1).x.N.D.action.act ((b z.1).x.N.A.included (b z.1).I (g z.1))
        ((b z.1).subBasis z.2).val)) := by
  let n := fun i => (b i).k
  exact RestoreRAM.actionAt (h.visible.seen.liftFin n)
    (fun z => (b z.1).x.N.A.included (b z.1).I (g z.1)) ((h.included g hg).liftFin n)
    (fun z => ((b z.1).subBasis z.2).val) h.expandedBasis

end Surface

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {u : α → Hit}

namespace Ready

variable (h : Ready Γ u)
include h

variable (q : ∀ i, (u i).b.taskType)

theorem matrix (g : ∀ i, ((u i).child (q i)).N.A.ambient)
    (hg : Scan.Table Γ (fun i => ((u i).child (q i)).amb (g i))) :
    Word Γ (fun i => Mail.matrix ((u i).child (q i)) (g i)) := by
  let n := fun i => (u i).b.k
  exact Mail.basisMatrix (x := fun i => (u i).child (q i)) g h.surface.k
    ((h.surface.liftFin n).contract (fun z => ((u z.1).child (q z.1)).action (g z.1) z.2)
      (h.surface.parentColumns g hg))

theorem actions : Word (Γ.bindFin fun i => ((u i).child (q i)).N.R.ambient.length)
    (fun z => Mail.matrix ((u z.1).child (q z.1))
      (((u z.1).child (q z.1)).N.R.ambient.get z.2)) := by
  let L := fun i => (u i).b.x.childR (u i).b.i
  let l := fun i => (L i).ambient
  have d := h.surface.visible.child (fun i => (u i).b.i) h.surface.shown
  have w := Atom.Probe.entries (l := l) (f := fun i => (u i).b.x.childAmb (u i).b.i)
    h.surface.ambient d.degree
  exact matrix (u := u ∘ Sigma.fst) (h.liftFin (fun i => (l i).length))
    (fun z => q z.1) (fun z => (l z.1).get z.2) w

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

