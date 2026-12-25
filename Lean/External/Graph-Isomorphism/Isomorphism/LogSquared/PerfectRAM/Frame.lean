module

public import Isomorphism.LogSquared.PerfectRAM.Picking
public import GIMachine.Quartic.Affine.Nonprincipal.Result

@[expose] public section

/-! # Reading the descended affine job on the short permutation domain -/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

open GI.LogSquared.Affine (Marker)
namespace Source

variable (u : Source) (main : GI.CFSG) (a b : u.Orbit)

abbrev localAction := (u.numbered main a).action

def view : Affine.Descent.View (u.frame main a) (u.localAction main a) where
  e := Equiv.refl _
  points := List.map_id _
  action := by
    intro g y
    change ((RightAction.ofPerm (u.imageGroup main a).subtype).toPerm g) y = g.val y
    rw [RightAction.toPerm_ofPerm]
    rfl

theorem simple : (u.frame main a).action.Simple :=
  Marker.frame_simple u.s.gamma a (u.choice main a) u.task.leaf.simple u.hn

theorem nonprincipal :
    ¬ GI.Vector.Affine.Principal (u.frame main a).action (u.equation main a b).f :=
  Marker.job_nonprincipal u.s.gamma a (u.choice main a) u.task.leaf.simple u.hn b

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (main : GI.CFSG) (hp : Num Γ (fun i => (Scales.mk (u i).s.x.d).P))
    (hd : Num Γ (fun i => (u i).s.x.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hp hd ha

theorem localGenerators : PermList Γ (fun i =>
    ((u i).frame main (a i)).gens.map ((u i).localAction main (a i))) := by
  dsimp only [Source.frame,Marker.frame]
  exact h.numbered main hp hd a ha

theorem localEvaluation (g : ∀ i, (u i).imageGroup main (a i))
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Word Γ (fun i => Affine.imageWord ((u i).frame main (a i)) (g i)) ∧
    Word Γ (fun i => Affine.row ((u i).frame main (a i)).coords
      (((u i).equation main (a i) (b i)).f (g i))) :=
  h.evaluate a b ha (fun i => (u i).pick main (a i) (g i)) (h.pick main hp hd a ha g hg)

include hb

set_option maxHeartbeats 550000 in
theorem frame : Affine.Data Γ (M := fun i => (u i).frame main (a i))
    (fun i => (u i).localAction main (a i)) (fun i => (u i).equation main (a i) (b i)) := by
  have k := h.cover a b ha hb
  refine Affine.Data.ofEvaluations (M := fun i => (u i).frame main (a i))
    (u := fun i => (u i).localAction main (a i)) (x := fun i => (u i).equation main (a i) (b i))
    k.prime (h.degree main hp hd a ha) k.width (h.localGenerators main hp hd a ha) k.basis k.target ?_
  intro β Δ e r he g hg
  exact (h.pull e r he).localEvaluation main (hp.pull e r he) (hd.pull e r he) (fun t => a (e t))
    (fun t => b (e t)) (ha.pull e r he) g hg

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
