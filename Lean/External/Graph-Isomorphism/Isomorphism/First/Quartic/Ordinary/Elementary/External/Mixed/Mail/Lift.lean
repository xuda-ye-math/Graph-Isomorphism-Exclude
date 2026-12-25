module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Mail.Columns
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Kernel
public import GIMachine.Quartic.Solvable.Evaluate.Operations

@[expose] public section

/-!
# Lifting generator matrices to arbitrary ambient elements

A genuine right action gives an ordinary linear representation. Sifting
against the faithful permutation cover then propagates the ordered basis
images. The auxiliary cocycle in the evaluation procedure is identically zero.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail

open Formula Image GI.RAM.Quartic GI.Faithful
open Mixed.Prime (Job)
open Mixed.Replay (wrap receipts)

def view (t : Job) :=
  let _ := t.N.A.ambientEq
  SelectionRAM.view (RightAction.ofPerm t.amb)
    (by rw [RightAction.toPerm_ofPerm]; exact EqualizerRAM.ambient_faithful t.N.R t.B.v)
    (Equiv.refl _)

theorem acting (t : Job) :
    ((view t).act : t.N.A.ambient →* Perm t.a.width) = t.amb := by
  ext g j
  change ((RightAction.ofPerm t.amb).toPerm g j).val = _
  rw [RightAction.toPerm_ofPerm]
  rfl

def model (t : Job) (g : Genuine t) : Evaluate.Action where
  view := view t
  p := t.B.p
  V := t.N.V
  ρ :=
    { act := fun a => (t.N.D.action.act a).toLinearMap
      act_one := t.N.D.one
      act_mul := g }
  a := t.r
  f := fun _ => 0
  law := by
    intro a b
    rw [map_zero,add_zero]

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Job}

namespace Wire

variable (h : Wire Γ x)

include h

theorem known (g : ∀ i, Genuine (x i)) :
    Evaluate.Known Γ (fun i => model (x i) (g i)) where
  degree := h.total
  prime := h.prime
  width := Nonunit.basis_width (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (fun i => (x i).b) h.n
  basis := Nonunit.basis_rows (p := fun i => (x i).B.p) (V := fun i => (x i).N.V)
    (fun i => (x i).b) h.prime h.n

theorem lifted : PermList Γ (fun i => (x i).N.R.ambient.map (view (x i)).act) :=
  Word.congr h.ambient fun i => congrArg (Codec.permutation (x i).a.width).list.put
    (congrArg (fun f : (x i).N.A.ambient →* Perm (x i).a.width =>
      (x i).N.R.ambient.map f) (acting (x i)).symm)

theorem evaluate (g : ∀ i, Genuine (x i)) (u : ∀ i, (x i).N.A.ambient)
    (hu : Scan.Table Γ (fun i => (x i).amb (u i))) :
    Word Γ (fun i => matrix (x i) (u i)) := by
  let l := fun i => (x i).N.R.ambient
  let n := fun i => (l i).length
  have tagged : Scan.Table Γ (fun i => (view (x i)).act (u i)) :=
    Word.congr hu fun i => congrArg (Codec.permutation (x i).a.width).put
      (DFunLike.congr_fun (acting (x i)).symm (u i))
  have k := h.known g
  exact (k.evaluate l (fun i => (x i).N.R.ambient_top) h.lifted
    (Archive.Visible.entries h.generators) (k.zero.liftFin n) u tagged).1

end Wire

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Mail
