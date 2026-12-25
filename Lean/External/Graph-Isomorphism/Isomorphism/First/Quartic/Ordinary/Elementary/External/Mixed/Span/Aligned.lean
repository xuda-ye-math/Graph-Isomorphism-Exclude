module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Span.Correction

@[expose] public section

/-!
# Acting by a corrected operator in either direction
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

open Formula Image GI.Position.Equalizer GI.RAM.Quartic
open GI.Faithful GI.Position.Batches.Mixed GI.Primitive Module
open GI.FiniteAlgebra (Coordinates)


open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.Position.Batches GI.RAM.Quartic.Elimination

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {x : α → Prime.Job}

variable (h : Prime.Seen Γ x)

include h

variable (g : ∀ i, (x i).N.A.ambient) (u : ∀ i, (x i).N.Cˣ)
    (hg : Scan.Table Γ (fun i => (x i).amb (g i)))
    (hu : Word Γ (fun i => scalar (x i) (value (x i) (u i))))

include hg hu

theorem move (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row ((x i).N.D.move (g i) (u i) (v i))) :=
  scalarAt h _ _ hu (RestoreRAM.actionAt h g hg v hv)

theorem moveMatrix : Word Γ (fun i => (x i).rows
    ((x i).r.gens.map ((x i).N.D.move (g i) (u i)))) := by
  let n := fun i => (x i).N.n
  have seen := h.liftFin n
  exact RestoreRAM.images h (fun i => (x i).N.D.move (g i) (u i))
    (move seen (fun z => g z.1) (fun z => u z.1) (hg.liftFin n) (hu.liftFin n)
      (fun z => (x z.1).b z.2) (RestoreRAM.atBasis seen Sigma.snd (Num.finIndex Γ n)))

theorem undo (v : ∀ i, (x i).N.V) (hv : Word Γ (fun i => (x i).row (v i))) :
    Word Γ (fun i => (x i).row (((x i).N.D.move (g i) (u i)).symm (v i))) :=
  Operators.inverse (fun i => (x i).r) (fun i => (x i).r)
    (fun i => (x i).N.D.move (g i) (u i)) v h.prime (RestoreRAM.width h) (RestoreRAM.width h)
    (RestoreRAM.basis h) (moveMatrix h g u hg hu) hv

theorem target (v : ∀ i, (x i).N.V)
    (hv : ∀ i, (x i).N.D.move (g i) (u i) (v i) = (x i).N.y) :
    Word Γ (fun i => (x i).row (v i)) := by
  apply (undo h g u hg hu (fun i => (x i).N.y) h.target).congr
  intro i
  rw [← hv i,LinearEquiv.symm_apply_apply]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Span

