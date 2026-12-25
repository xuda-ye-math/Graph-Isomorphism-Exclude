module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Child
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Fields
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Gamma
public import Isomorphism.First.Quartic.Ordinary.RowLayer.Images
public import GIMachine.Quartic.Affine.Seed.Routes

@[expose] public section

/-!
# Numbering the top-kernel orbits of the seed

Use the faithful leaf action for group elements and its action on the
factor labels for the orbit test. The latter action can have a kernel.
The orbit enumeration, the chosen representative and the transport
between representatives use exactly the list order in the reduction.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

namespace Source

variable (u : Source)

abbrev Orbit := u.w.Orbit u.s.gamma
abbrev L := u.w.orbitLayer u.s.gamma

def system : Rows.Orbits.System where
  v := Affine.Nonprincipal.view u.s.view
  n := u.w.points.length
  ρ := u.w.rowAction
  U := listGroup u.s.gamma
  gens := u.s.gamma
  generates := rfl

theorem act : u.system.v.act = Jobs.cover u.N :=
  Affine.Nonprincipal.view_act u.s.view

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

theorem orbits : Rows.Orbits.Known Γ (fun i => (u i).system) := by
  refine ⟨h.seed.degree,h.seed.rows,?_,?_⟩
  · apply Word.congr h.basic.gamma
    intro i
    dsimp only
    rw [Source.act]
    rfl
  · intro β Δ e inc g hg
    have ht : Scan.Table Δ (fun a => Jobs.cover (u (e a)).N (g a)) := by
      apply Word.congr hg
      intro a
      dsimp only
      rw [Source.act]
      rfl
    exact (h.seed.pull e inc.port inc.value).outer g ht

theorem count : Num Γ (fun i => (u i).L.count) := h.orbits.classes

theorem child (j : ∀ i, (u i).Orbit) (hj : Num Γ (fun i => (j i).val)) :
    Num Γ (fun i => ((u i).L.child (j i)).val) :=
  h.orbits.child j hj

theorem rep (j : ∀ i, (u i).Orbit) (hj : Num Γ (fun i => (j i).val)) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N
      ((u i).w.pos ((u i).w.orbitRep (u i).s.gamma (j i)))) :=
  h.seed.position _ (h.child j hj)

theorem send (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Scan.Table Γ (fun i => Jobs.cover (u i).N
      ((u i).w.orbitSend (u i).s.gamma (a i) (b i))) := by
  apply Word.congr (((h.rep a ha).inv h.seed.degree).mul (h.rep b hb) h.seed.degree)
  intro i
  simp only [GI.Vector.Affine.Job.Seed.orbitSend, GI.Vector.Affine.Job.Seed.send, map_mul, map_inv]

theorem outer (g : ∀ i, (u i).N.G)
    (hg : Scan.Table Γ (fun i => Jobs.cover (u i).N (g i))) :
    Scan.Table Γ (fun i => (u i).L.action.toPerm (g i)) :=
  h.orbits.descend _ _ (h.seed.outer g hg) (fun i k => (u i).L.layer.respects k (g i)⁻¹)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
