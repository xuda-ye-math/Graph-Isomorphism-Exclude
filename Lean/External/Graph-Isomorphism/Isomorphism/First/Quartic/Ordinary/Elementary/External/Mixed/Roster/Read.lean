module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Roster.Action
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Equalizer.Child.Block
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Reading the outer and local coordinates of each numbered generator

Moving the identity in a local domain yields the local multiplier.
The two positions involved have the same color, so the returned
local rank is also the required input rank.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header

open Formula Image GI.RAM.Quartic.Spectral GI.Faithful
open GI.Position.Batches GI.Position.Batches.Mixed GI.Position.Equalizer

variable {α β : Type} {Γ : Formula.Context α} {Δ : Formula.Context β} {e : β → α} {x : α → Cell}
variable {g : ∀ i, (x i).Y.ambient}

theorem Access.readOuter (h : Access Γ x)
    (t : Scan.Table Γ (fun i => (x i).amb (g i))) (a : ∀ i, (x i).X) (ha : Site Γ x a) :
    Site Γ x (fun i => (g i).val.outer (a i)) := by
  have frontTable : Scan.Table Γ (fun i => front (x i) (g i)) :=
    Atom.Pointwise.left_table h.size t (fun _ => Lift.left _)
  apply site.mpr
  apply (frontTable.apply (j := fun i => pos (x i) (a i)) (site.mp ha)).congr
  intro i
  rw [front_apply]

theorem Access.readBase (h : Access Γ x)
    (t : Scan.Table Γ (fun i => (x i).amb (g i))) (a : ∀ i, (x i).X) (ha : Site Γ x a) :
    Entry Γ x a (fun i => (g i).val.base (a i)) := by
  have back : Scan.Table Γ (fun i => suffix (x i) (g i)) :=
    EqualizerRAM.Slots.suffix (p := fun i => front (x i) (g i)) h.size h.points t
  have num := (back.inv h.points).apply
    (j := fun i => (x i).v ((x i).Y.identityPoint (a i))) (h.anchor a ha)
  let p := fun i => (x i).Y.mixedAction.act ((x i).Y.identityPoint (a i)) (g i)
  have known : Known Γ x p := by
    apply (h.atPoint _ num).congr
    intro i
    dsimp only [p]
    rw [inverse,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  have val := (unpack (x := x) (p := p) known).2
  have eq : ∀ i, (p i).val.2 = (g i).val.base (a i) :=
    fun i => congrArg Prod.snd ((x i).Y.identityPoint_apply (a i) (g i))
  rw [← funext eq]
  apply h.transfer _ val
  intro i
  change (x i).Y.color ((g i).val.outer⁻¹ (a i)) = _
  have e := (x i).Y.color_eq (g i) ((g i).val.outer⁻¹ (a i))
  rw [Equiv.Perm.inv_def,Equiv.apply_symm_apply] at e
  exact e.symm

set_option maxHeartbeats 800000 in
theorem Access.motion (h : Access Γ x) (t : Scan.Table Γ (fun i => (x i).amb (g i))) :
    Motion Γ x g where
  outer {_} {_} {f} inc := (h.weaken inc).readOuter (g := fun i => g (f i)) (Word.weaken t inc)
  base {_} {_} {f} inc := (h.weaken inc).readBase (g := fun i => g (f i)) (Word.weaken t inc)

theorem Access.ambientAt (h : Access Γ x) (r : Roster Γ x)
    (j : ∀ i, Fin (x i).D.ambient.length) (hj : Num Γ (fun i => (j i).val)) :
    Motion Γ x (fun i => (x i).D.ambient.get (j i)) :=
  h.motion (Atom.Probe.get (l := fun i => (x i).D.ambient) (f := fun i => (x i).amb)
    r.ambient (h.size.add h.points) (i := j) hj)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.EvaluationRAM.Header
