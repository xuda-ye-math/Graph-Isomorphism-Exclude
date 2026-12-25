module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Transfer
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Conjugate
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Catalogue
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Route

@[expose] public section

/-!
# Reading the base action of a wreath element

The image of a loop through a factor is first computed on the quotient
generators and then transported on the canonical alphabet. All entries
of the automorphism table come from the visible action of the loop.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

abbrev Source.letterPerm (u : Source) (a : u.Orbit) :=
  letI := u.w.imageEq (u.ref a)
  (u.w.orbitAlphabet u.s.gamma a).perm

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))

include hw

set_option maxHeartbeats 550000 in
theorem automorphism (j : ∀ i, (u i).w.Row) (hj : Num Γ (fun i => (j i).val))
    (g : ∀ i, (u i).fixer (j i))
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i).val)) :
    Scan.Table Γ (fun i => ((u i).catalogue (j i)).alpha.perm ((u i).aut (j i) (g i))) := by
  have hd := h.display j hj
  have z := transfer (Γ := Γ) (G := fun i => ((u i).onLift (j i)).G)
    (H := fun i => ((u i).display (j i)).G)
    (m := fun i => ((u i).onLift (j i)).n) (n := fun i => ((u i).display (j i)).n)
    (fun i => ((u i).onLift (j i)).act) (fun i => ((u i).display (j i)).act)
    (fun i => (u i).projection (j i)) (fun i => ((u i).onLift (j i)).faithful)
    (fun i => (u i).factors (j i)) (fun i => (u i).w.liftedGenerators_eq _)
    (fun i => (u i).aut (j i) (g i)) (fun i => (u i).conjugate (j i) (g i))
    (fun i => (u i).projects (j i) (g i)) h.seed.degree hd.1 (h.lifted j hj) hd.2
    (h.conjugate j hj g hg)
  exact (h.catalogue j hj hw).action (fun i => (u i).aut (j i) (g i)) z

theorem letters (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val)) :
    Num Γ (fun i => (u i).w.orbitSize (u i).s.gamma (a i)) :=
  (h.catalogue (fun i => (u i).L.child (a i)) (h.child a ha) hw).size

set_option maxHeartbeats 650000 in
theorem baseAction (a : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (j : ∀ i, (u i).Position (a i)) (hj : Num Γ (fun i => ((u i).row (a i) (j i)).val))
    (g : ∀ i, (u i).stab (a i)) (hg : Scan.Table Γ (fun i => (u i).embed (a i) (g i))) :
    Scan.Table Γ (fun i => (u i).letterPerm (a i)
      (((u i).w.orbitAut (u i).s.gamma (a i) (g i)).base (j i))) := by
  have hh := h.automorphism hw (fun i => (u i).L.child (a i)) (h.child a ha)
    (fun i => (u i).route (a i) (j i) (g i)) (h.route a ha j hj g hg)
  exact hh

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
