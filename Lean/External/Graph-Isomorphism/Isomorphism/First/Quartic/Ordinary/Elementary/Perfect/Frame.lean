module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Picking
public import GIMachine.Quartic.Affine.Nonprincipal.Result

@[expose] public section

/-!
# The local affine packet and first visible section

The numbered image uses fewer generators than the cover. Its cocycle
and matrices are evaluated at the actual chosen lifts. The resulting
packet drives the existing first-section search on that image.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.Quartic

namespace Source

variable (u : Source) (a b : u.Orbit)

abbrev localAction := (u.numbered a).action

def view : Affine.Descent.View (u.frame a) (u.localAction a) where
  e := Equiv.refl _
  points := List.map_id _
  action := by
    intro g y
    change ((RightAction.ofPerm (u.imageGroup a).subtype).toPerm g) y = g.val y
    rw [RightAction.toPerm_ofPerm]
    rfl

theorem simple : (u.frame a).action.Simple :=
  u.w.orbitFrame_simple u.s.gamma a u.task.leaf.simple u.hn

theorem nonprincipal :
    ¬ GI.Vector.Affine.Principal (u.frame a).action (u.equation a b).f :=
  u.w.orbitJob_nonprincipal u.s.gamma a u.task.leaf.simple u.hn b

abbrev first := (u.equation a b).first (u.simple a) (u.nonprincipal a b)
def output := Affine.Nonprincipal.dispatch (u.localAction a) (u.first a b).out

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hw ha

theorem localGenerators : PermList Γ (fun i =>
    ((u i).frame (a i)).gens.map ((u i).localAction (a i))) := by
  dsimp only [Source.frame,GI.Vector.Affine.Job.Seed.orbitFrame]
  exact h.numbered hw a ha

theorem localEvaluation (g : ∀ i, (u i).imageGroup (a i))
    (hg : Scan.Table Γ (fun i => (g i).val)) :
    Word Γ (fun i => Affine.imageWord ((u i).frame (a i)) (g i)) ∧
    Word Γ (fun i => Affine.row ((u i).frame (a i)).coords
      (((u i).equation (a i) (b i)).f (g i))) :=
  h.evaluate a b ha (fun i => (u i).pick (a i) (g i)) (h.pick hw a ha g hg)

include hb

set_option maxHeartbeats 550000 in
theorem frame : Affine.Data Γ (M := fun i => (u i).frame (a i))
    (fun i => (u i).localAction (a i)) (fun i => (u i).equation (a i) (b i)) := by
  have k := h.cover a b ha hb
  refine Affine.Data.ofEvaluations (M := fun i => (u i).frame (a i))
    (u := fun i => (u i).localAction (a i)) (x := fun i => (u i).equation (a i) (b i))
    k.prime (h.degree hw a ha) k.width (h.localGenerators hw a ha) k.basis k.target ?_
  intro β Δ e r he g hg
  exact (h.pull e r he).localEvaluation (hw.pull e r he) (fun t => a (e t))
    (fun t => b (e t)) (ha.pull e r he) g hg

theorem first : Word Γ (fun i => (u i).output (a i) (b i)) :=
  Affine.Nonprincipal.first (h.frame hw a b ha hb) (fun i => (u i).view (a i))
    (fun i => (u i).simple (a i)) (fun i => (u i).nonprincipal (a i) (b i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
